#!/usr/bin/env bash
# Regenerate every results file.  Needs: python env with z3 + pysat, cadical on PATH.
set -euo pipefail
cd "$(dirname "$0")"
( cd tracks/A-reflection-algebra/code && python3 laver.py > ../results/laver_harness.json \
  && python3 injection_bracket.py > ../results/injection_bracket.json \
  && python3 embedding_algebra.py 18 5 6 > ../results/embedding_algebra.json \
  && python3 qi_patterns.py 10 7 > ../results/qi_patterns.json \
  && python3 qi_transfer.py 19 8 300 > ../results/qi_transfer.json \
  && python3 blp_census.py 300 > ../results/blp_census.json \
  && python3 short_rows.py > ../results/short_rows.json \
  && python3 forest_rank.py > ../results/forest_rank.json \
  && python3 mixed.py 7 > ../results/mixed.json \
  && python3 units.py 9 > ../results/units.json \
  && python3 nest_rows.py > ../results/nest_rows.json \
  && python3 transfer_rows.py > ../results/transfer_rows.json \
  && python3 gen_rows.py > ../results/gen_rows.json \
  && python3 level2.py 9 > ../results/level2.json \
  && python3 base_rows.py > ../results/base_rows.json \
  && python3 level2_terms.py 9 > ../results/level2_terms.json \
  && python3 level3.py 9 > ../results/level3.json \
  && python3 level3_terms.py 9 > ../results/level3_terms.json )
( cd tracks/C-collatz/code && python3 collatz.py > ../results/collatz_round1.json \
  && python3 rewriting.py > ../results/rewriting.json \
  && python3 triangular.py > ../results/triangular.json \
  && python3 orbit_certificates.py > ../results/orbit_certificates.json \
  && python3 desc_cnf.py 20 13 900 > ../results/desc_cnf.json 2> ../results/desc_cnf.log \
  && python3 desc_leaves.py 11 > ../results/desc_leaves.json \
  && python3 desc_scale.py 12 22 3000 > ../results/desc_scale.json 2> ../results/desc_scale.log \
  && python3 coalescence.py 24 > ../results/coalescence.json \
  && python3 cube_cover.py 11 > ../results/cube_cover.json \
  && python3 late_witness.py 15 300 > ../results/late_witness.json \
  && python3 collatz_tautologies.py 20 400 > ../results/collatz_tautologies.json 2> ../results/collatz_tautologies.log )
( cd tracks/D-equational-reflection/code && python3 seeded_census.py > ../results/seeded_census.json \
  && python3 law_census.py > ../results/law_census.json \
  && python3 strat_frames.py > ../results/strat_frames.json \
  && python3 twisted_ternary.py > ../results/twisted_ternary.json )
( cd tracks/B-finite-reflection/code && python3 run_ref.py 150 > ../results/ref_profiles.json 2> ../results/ref_profiles.log )
echo done
