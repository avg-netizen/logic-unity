# Names in Lean for the steps of `PROOF.md`

**If you read `PROOF.md` as an independent reader: please do not open this file before you have written down your verdicts** (section 18 there).

24 December 2026, Claude (Opus 5.6), subagents. This was section 16 of `PROOF.md`. The numbers in the first column are the sections there.

For comparison only. The modules `RoadWeakBase…` prove these statements in every model of RCA₀, nonstandard numbers included; there, each number counts as an object of every kind, so some statements carry an extra condition on the form of the code. Namespace `LogicUnity.CrossRepo.WeakBase`; names with `Skl.` are in its part `Skl`.

| Step | Lean | Module |
|---|---|---|
| 1.3 | `rec_size`, `rec_unique` | `FinRec` |
| 1.4 | `Tr`, `Emb`, `emb_atom`, `emb_node`, `KT` | `FinTree` |
| 2.1 to 2.3 | `ad_om`, `ins`, `mp`, `cN_def`, `cE_def`, `cC_def`, `s3_eq` | `FinNota`, `FinCmp`, `FinOrd` |
| 2.4, 3 | `sadd`, `smul`, `lv`, `sl`, `sn`, `cf`, `proc`, `rd`, `sm`, `cp_def`, `sA_def`, `sh_def` | `FinScript`, `FinSource`, `FinCover` |
| 4 | `tid_mv`, `wjoin`, `wtg`, `pwW_om`, `digs_tm`, `rea_mv`, `can` | `FinCanon` |
| 5.1 to 5.3 | `eact_rel`, `eact_up`, `eact_unr`, `eact_dn`, `Bl`, `dbl`, `Tb_zero`, `Tb_succ`, `Lb`, `RR_seed`, `RR_rai`, `RR_mov`, `wr_cons`, `prt` | `TapRow` |
| 5.4 | `prs`, `DD_def`, `dst`, `Mv`, `mvO`, `mvI`, `St_nil`, `St_def`, `evt`, `wid`, `pak` | `TapParse` |
| 5.5 | `srcT`, `Cod`, `cLt` | `TapLegal` |
| 6.1 | `proc_nil`, `proc_say`, `proc_seq`, `proc_loop` | `FinScript` |
| 6.2, 6.3 | `rec_fuel`, `tunr_le`, `tdn_le`, `wid_ne`, `wid_le`, `fn_St`, `fn_DD`, `fn_prs` | `FinBound`, `TapRow`, `TapParse` |
| 6.4 | `cod_mem`, `clt_mem` | `TapLegal` |
| 7.1 | `cN_T3`, `eq_of_cN` | `FinOrd`, `FinNota` |
| 7.2 | `NT.aux_add`, `NT.add_assoc'`, `NT.add_zero'`, `nf_ad`, `nf_mp` | `FinNota` |
| 7.3 | `NT.le_add_l`, `NT.le_add_r`, `NT.lt_add_pos`, `NT.absorb_or`, `NT.add_mono` | `FinNota` |
| 7.4 | `NT.mw_add`, `NT.one_mw`, `NT.pw_add`, `NT.mw_pos`, `NT.mw_mono`, `NT.le_mw`, `NT.pw_le_mw`, `NT.lt_pw` | `FinNota` |
| 7.5, 7.6 | `Skl.ins_same`, `Skl.ins_top`, `Skl.cf_live_ws` | `SklWord`, `SklSkel` |
| 8.1 | `cE_swap`, `cC_swap` | `FinOrd` |
| 8.2, 8.3 | `scan_mono`, `scan_dual`, `scan` | `FinOrd` |
| 8.4, 8.5, 8.6 | `parts`, `cmp_trans`, `cE_T3`, `cC_T3`, `mv_mono` | `FinOrd` |
| 9.1, 9.2 | `tl_lt_self`, `go_sadd`, `go_smul`, `go_sm` | `FinSum` |
| 9.3 to 9.5 | `le_sadd_l`, `le_sadd_r`, `sadd_mono` | `FinSum` |
| 9.6, 9.7 | `sadd_assoc`, `smul_smul`, `le_smul`, `smul_mono` | `FinSum` |
| 9.8, 9.9 | `sm_live`, `sm_mono`, `pb_sadd`, `pb_smul`, `pb_le` | `FinSum` |
| 10.1, 10.2 | `od_def`, `vl_def`, `lT_def`, `ex_iff`, `sr_iff`, `am_iff`, `lT_iff`, `sr_val`, `ex_am`, `ex_pb`, `go_vl` | `FinCover` |
| 10.3, 10.4 | `vl_sA`, `am_sA`, `ex_sA`, `od_sA`, `sr_sh`, `vl_sh` | `FinCover` |
| 10.5 to 10.8 | `stage_mono`, `od_mono`, `emb_mono`, `cover_mono`, `cover_clash` | `FinCover` |
| 11 | `no_descent_cod`, `no_descent_codes` | `FinChain` |
| 12.1 to 12.3 | `tidy_eq`, `rd_tidy`, `rd_unique` | `FinTidy` |
| 12.4 | `hp_mono`, `hp_tid` | `FinTidy` |
| 12.5 | `Skl.sl_on`, `Skl.sn_free`, `Skl.oc_proc`, `Skl.oc_rd`, `Skl.oc_rd_lt` | `SklBase`, `SklSkel` |
| 12.6 | `Skl.cf_sk`, `Skl.sm_sk`, `Skl.sk_sl`, `Skl.sk_proc`, `Skl.sk_rd` | `SklSkel` |
| 12.7, 12.8 | `Skl.sm_proc`, `Skl.cf_proc`, `Skl.proc_eq_sap`, `Skl.proc_sap`, `Skl.sm_sap`, `Skl.cf_sap`, `Skl.rd_app` | `SklApp` |
| 12.9, 12.10 | `Skl.sm_join`, `Skl.cf_join`, `Skl.scp_join`, `Skl.tag_spec`, `Skl.raise_spec`, `Skl.cps_spec`, `Skl.pwW_spec` | `SklWord` |
| 12.11, 12.12 | `Skl.digs_spec`, `Skl.sm_digs`, `cp_rais`, `rea_eq` | `SklWord`, `FinLin` |
| 13.1 | `St_ok`, `DD_leg`, `prs_leg`, `srcT_leg` | `TapLegal` |
| 13.2, 13.3 | `hp_cp`, `cp_can` | `FinLin` |
| 13.4 | `cod_eq`, `cod_total`, `cod_lin` (there by way of 14.1) | `TapLegal`, `FinLin` |
| Theorem | `cod_lin`, `kt_wo` | `FinLin` |
| 14.1 | `can_eq`, `cLt_iff`, `cov_clash` | `FinLin` |

On the standard numbers the objects of the models are those of the project's library: `Std.cE_std`, `Std.can_std`, `Std.prt_std`, `Std.prs_std`, `Std.cod_std`, `Std.clt_std`.

## Where the definitions are compared with their source

This belongs to section 15, point 1 of `PROOF.md`.

| Comparison | In Lean |
|---|---|
| Valid tapes: Qi, *Notes on Laver tables*, arXiv 2501.06733, version 5, Definition 2.6, "basic Laver pattern" | `RawBLPWellFormed.Valid`, which cites it; the wording in `lanes/main/mixed/EXPOSITION.md`, section 1, is equivalent: `Plain.valid_iff` |
| The rank of a tape: copying, completion and the sequence for a limit in the same paper | `HasRankRaw`; the wording of the same page on valid tapes: `Plain.plainRank_iff` |
| Tapes of legal sources are valid and have a rank; the order ≺ is the order of the ranks | `mixed_ranked`, `compare_right`, `canonical_exists`, `canonical_unique` |
| Trees, ⊴, canonical codes and ≺ of the formal version of sections 2 to 5 are, on the standard numbers, those of the library | `nat_main` (from `Std.cod_std`, `Std.clt_std`) |
