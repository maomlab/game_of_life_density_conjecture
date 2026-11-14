"""Work units: run, manifest, ingest."""
import json

import pytest

from gol_density import units

UNIT = {"id": "t-thin", "kind": "thin-lp", "why": "test",
        "params": {"heights": [4], "sector": "A2", "exact": "vertex", "save_certificate": True}}


def test_run_and_ingest(tmp_path):
    res = units.run_unit(UNIT, tmp_path / "run", echo=False)
    assert res["ok"]
    row = res["outcome"]["rows"][0]
    assert row["exact"]["value"] == "21/41" and row["exact"]["verified_on_all_words"]
    assert abs(row["bound"] - 21 / 41) < 1e-8
    assert res["provenance"]["package"] and "time_utc" in res["provenance"]
    assert units.check_manifest(tmp_path / "run") == []
    out = units.ingest(tmp_path / "run", tmp_path / "results")
    assert (tmp_path / "results" / "t-thin" / "result.json").exists()
    line = json.loads((tmp_path / "results" / "index.jsonl").read_text().splitlines()[-1])
    assert line["id"] == "t-thin" and "21/41" in line["summary"]
    assert "exact 21/41" in units.summarize(out)


def test_tampered_or_unfinished_runs_are_refused(tmp_path):
    units.run_unit(UNIT, tmp_path / "run", echo=False)
    (tmp_path / "run" / "result.json").write_text("{}")
    assert any("checksum" in p for p in units.check_manifest(tmp_path / "run"))
    with pytest.raises(RuntimeError):
        units.ingest(tmp_path / "run", tmp_path / "results")
    (tmp_path / "run" / "MANIFEST.sha256").unlink()
    assert "did not finish" in units.check_manifest(tmp_path / "run")[0]


def test_a_failing_unit_is_recorded_not_raised(tmp_path):
    res = units.run_unit({"id": "bad", "kind": "thin-lp", "params": {"heights": [4], "sector": "nonsense"}},
                         tmp_path / "bad", echo=False)
    assert not res["ok"] and "KeyError" in res["error"]
    assert units.check_manifest(tmp_path / "bad") == []
    assert units.summarize(res).startswith("FAILED")


def test_unknown_kind():
    with pytest.raises(KeyError):
        units.run_unit({"id": "x", "kind": "nope"})
