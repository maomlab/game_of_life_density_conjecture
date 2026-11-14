import pytest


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
