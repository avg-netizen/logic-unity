| From | File `RoadCrossRoot…` | Line | Old | New |
|---|---|---|---|---|
| audit-8 | `MainClass` | 60 | and every tape of the class with this rank has at least `4m+6` rows. So the difference has no bound. | and every tape of the class with this rank has at least `4m+6` rows. That the class has one, with exactly `4m+6` rows, is `shorter_both` in `RoadCrossRootUniqGap`; so the difference has no bound. |
| audit-8 | `UniqHalf` | 176 | /-- The saving is not bounded. -/ | /-- Against the length of `stem ++ tapeS (.low f)` the saving is not bounded. This is the least length in the class: `class_least` in `RoadCrossRootUniqGap`. -/ |
| audit-8 | `OpsSlowEx` | 8 | * **`rows_omega`**: at rank ω equality holds for every `n`. `rows_square`: at rank ω² call `n` | * **`rows_omega`**: for `tapW`, of rank ω, equality holds for every `n`; not for every tape of rank ω. `rows_square`: for `tapW2`, of rank ω², call `n` |
| audit-8 | `OpsSlowEx` | 8 | **`rows_ww`**: at rank ω^ω, with | **`rows_ww`**: for `wwT`, of rank ω^ω, with |
| audit-8 | `OpsSlowEx` | 37 | /-- **At rank ω the bound is attained** for every `n`: | /-- **At one tape of rank ω the bound is attained** for every `n`: |
| audit-8 | `OpsSlowEx` | 43 | /-- At rank ω²: `2·2^(n+1)+2` rows | /-- At one tape of rank ω²: `2·2^(n+1)+2` rows |
| audit-8 | `OpsSlowEx` | 51 | /-- **At rank ω^ω**: with | /-- **At one tape of rank ω^ω**: with |
