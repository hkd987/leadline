# Regression test for the counterexample Breeze found: residues 8 and 9 fall outside TABLE.
from helpers.domain.slot import TABLE, slot


def test_slot_is_total_for_names_hashing_past_the_table():
    for i in range(200):
        assert slot(f"n{i}") in TABLE
