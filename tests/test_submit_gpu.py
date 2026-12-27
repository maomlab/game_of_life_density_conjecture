"""hpc/submit.py: a unit, or the command line, names the card and the PyTorch it needs."""
import json
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def _script(tmp_path, res, *args):
    (tmp_path / "torchdir" / "torch").mkdir(parents=True, exist_ok=True)
    env = tmp_path / "cluster.env"
    env.write_text(f"SLURM_ACCOUNT=a\nCPU_PARTITION=c\nBIGMEM_PARTITION=b\nGPU_PARTITION=g\nGPU_GRES=gpu:x\nREPO={ROOT}\nRUNS={tmp_path}\nIMAGE=i.sif\nLEAN_IMAGE=l.sif\n")
    unit = tmp_path / "u.json"
    unit.write_text(json.dumps(dict(id="zz-test-submit-gpu", kind="strip-coupled-eta", params={}, resources=dict(partition="gpu", gpus=1, **res))))
    p = subprocess.run([sys.executable, os.path.join(ROOT, "hpc", "submit.py"), str(unit), "--env", str(env), *args], capture_output=True, text=True)
    out = os.path.join(ROOT, "hpc", "jobs", "zz-test-submit-gpu.sbatch")
    text = open(out).read() if os.path.exists(out) else ""
    if text:
        os.remove(out)
    return p, text


def test_card_and_torch(tmp_path):
    _, a = _script(tmp_path, {})
    assert "--partition=g\n" in a and "--gres=gpu:x:1\n" in a and f"--env PYTHONPATH={ROOT}/src " in a
    _, b = _script(tmp_path, {"gpu_partition": "g2", "gpu_gres": "gpu:y", "torch": "{runs}/torchdir"})
    t = str(tmp_path / "torchdir")
    assert "--partition=g2\n" in b and "--gres=gpu:y:1\n" in b and f"--bind {t}:{t} " in b and f"--env PYTHONPATH={t}:{ROOT}/src " in b
    _, c = _script(tmp_path, {"gpu_partition": "g2", "gpu_gres": "gpu:y"}, "--gpu-partition", "g3", "--gpu-gres", "gpu:z")
    assert "--partition=g3\n" in c and "--gres=gpu:z:1\n" in c
    p, d = _script(tmp_path, {"torch": "/nowhere"})
    assert p.returncode and not d
