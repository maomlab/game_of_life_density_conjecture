import pytest


@pytest.fixture(scope="session", autouse=True)
def outside_any_job():
    """The units read the time limit of the job around them; the tests must not depend on whether they run in one
    (2026-12-25: two tests failed inside an interactive SLURM job only).  Not the function's monkeypatch: tests undo that."""
    with pytest.MonkeyPatch.context() as mp:
        for var in ("GOL_DENSITY_DEADLINE", "SLURM_JOB_ID", "SLURM_JOB_START_TIME", "SLURM_JOB_END_TIME"):
            mp.delenv(var, raising=False)
        yield


@pytest.fixture(scope="session")
def a2_triples():
    from gol_density.thin import words as W
    return W.row_triples(3, W.make_sector("A2"))


def pytest_collection_modifyitems(config, items):
    from gol_density import ctools
    try:
        ctools.find_tool("fam_tight")
        have = True
    except FileNotFoundError:
        have = False
    skip = pytest.mark.skip(reason="C tools not built (make -C csrc)")
    for item in items:
        if "ctools" in item.keywords and not have:
            item.add_marker(skip)
