"""The last module of an exported certificate for every period: its closing rewrite must name the certificate that the theorem
is applied to (2026-12-27: with the tie on wider blocks it named the narrower one, and the module failed after 36 CPU-hours)."""
import re
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'search'))


@pytest.mark.parametrize('wide', [0, 17552])
def test_closing_rewrite_names_the_certificate_of_the_theorem(tmp_path, wide):
    from strip_lean_export3 import timed_final
    timed_final('Abc', 'StripAbc', str(tmp_path), '/-!\n', 25149944, 28, 158782, 16777216, wide=wide)
    t = (tmp_path / 'StripAbcFinal.lean').read_text()
    used = re.search(r'TabCert2W\.density_timedW (\w+)|TabCert2C\.density_timed \(T := (\w+)\)', t)
    used = used.group(1) or used.group(2)
    assert used == ('AbcTW' if wide else 'AbcT')
    assert re.findall(r'have h[ηD] : (\w+)\.(eta|D) = (\d+) := rfl', t) == [(used, 'eta', '158782'), (used, 'D', '16777216')]
