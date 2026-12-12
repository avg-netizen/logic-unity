"""Finite regression for A-R266; the infinite claims are proved separately.

Every binary word below is followed by inclusion forever. The evaluator uses
the jump recurrence, then compares with the independently derived closed form.
"""

from functools import lru_cache
from itertools import product


def test_all_seven_choice_schedules():
    checked = 0
    for choices in product((0, 1), repeat=7):
        counts = [0]
        for choice in choices:
            counts.append(counts[-1] + choice)
        terminal = len(choices)

        @lru_cache(None)
        def rank(stage, slot):
            if slot == 0:
                return 0
            if stage >= terminal:
                return slot
            # All later branches past terminal are identical to the branch
            # at terminal because their maps are inclusions.
            return max(
                rank(width, 2 ** (counts[width] - counts[stage]) * slot - 1) + 1
                for width in range(stage + 1, terminal + 1)
            )

        for stage in range(terminal + 1):
            for slot in range(min(2**stage, 12) + 1):
                expected = 2 ** (counts[terminal] - counts[stage]) * slot
                assert rank(stage, slot) == expected, (choices, stage, slot)
                checked += 1
    assert checked == 9088
