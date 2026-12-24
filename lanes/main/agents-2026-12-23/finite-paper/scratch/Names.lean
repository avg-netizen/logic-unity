import LogicUnity.CrossRepo.RoadWeakBaseFinLin
import LogicUnity.CrossRepo.RoadWeakBaseFinLinStd
import LogicUnity.CrossRepo.RoadWeakBaseSklWord
import LogicUnity.CrossRepo.RoadWeakBaseTapStdParse
import LogicUnity.CrossRepo.RoadWeakBaseFinCanonStd
/-! Every Lean name in section 16 of `PROOF.md` exists. Written by script. -/
section
open LogicUnity.CrossRepo.WeakBase
#check @rec_size
#check @rec_unique
#check @Tr
#check @Emb
#check @emb_atom
#check @emb_node
#check @KT
#check @ad_om
#check @ins
#check @mp
#check @cN_def
#check @cE_def
#check @cC_def
#check @s3_eq
#check @sadd
#check @smul
#check @lv
#check @sl
#check @sn
#check @cf
#check @proc
#check @rd
#check @sm
#check @cp_def
#check @sA_def
#check @sh_def
#check @tid_mv
#check @wjoin
#check @wtg
#check @pwW_om
#check @digs_tm
#check @rea_mv
#check @can
#check @eact_rel
#check @eact_up
#check @eact_unr
#check @eact_dn
#check @Bl
#check @dbl
#check @Tb_zero
#check @Tb_succ
#check @Lb
#check @RR_seed
#check @RR_rai
#check @RR_mov
#check @wr_cons
#check @prt
#check @prs
#check @DD_def
#check @dst
#check @Mv
#check @mvO
#check @mvI
#check @St_nil
#check @St_def
#check @evt
#check @wid
#check @pak
#check @srcT
#check @Cod
#check @cLt
#check @proc_nil
#check @proc_say
#check @proc_seq
#check @proc_loop
#check @rec_fuel
#check @tunr_le
#check @tdn_le
#check @wid_ne
#check @wid_le
#check @fn_St
#check @fn_DD
#check @fn_prs
#check @cod_mem
#check @clt_mem
#check @cN_T3
#check @eq_of_cN
#check @NT.aux_add
#check @NT.add_assoc'
#check @NT.add_zero'
#check @nf_ad
#check @nf_mp
#check @NT.le_add_l
#check @NT.le_add_r
#check @NT.lt_add_pos
#check @NT.absorb_or
#check @NT.add_mono
#check @NT.mw_add
#check @NT.one_mw
#check @NT.pw_add
#check @NT.mw_pos
#check @NT.mw_mono
#check @NT.le_mw
#check @NT.pw_le_mw
#check @NT.lt_pw
#check @Skl.ins_same
#check @Skl.ins_top
#check @Skl.cf_live_ws
#check @cE_swap
#check @cC_swap
#check @scan_mono
#check @scan_dual
#check @scan
#check @parts
#check @cmp_trans
#check @cE_T3
#check @cC_T3
#check @mv_mono
#check @tl_lt_self
#check @go_sadd
#check @go_smul
#check @go_sm
#check @le_sadd_l
#check @le_sadd_r
#check @sadd_mono
#check @sadd_assoc
#check @LogicUnity.CrossRepo.WeakBase.smul_smul
#check @le_smul
#check @smul_mono
#check @sm_live
#check @sm_mono
#check @pb_sadd
#check @pb_smul
#check @pb_le
#check @od_def
#check @vl_def
#check @lT_def
#check @ex_iff
#check @sr_iff
#check @am_iff
#check @lT_iff
#check @sr_val
#check @ex_am
#check @ex_pb
#check @go_vl
#check @vl_sA
#check @am_sA
#check @ex_sA
#check @od_sA
#check @sr_sh
#check @vl_sh
#check @stage_mono
#check @od_mono
#check @emb_mono
#check @cover_mono
#check @cover_clash
#check @no_descent_cod
#check @no_descent_codes
#check @tidy_eq
#check @rd_tidy
#check @rd_unique
#check @hp_mono
#check @hp_tid
#check @Skl.sl_on
#check @Skl.sn_free
#check @Skl.oc_proc
#check @Skl.oc_rd
#check @Skl.oc_rd_lt
#check @Skl.cf_sk
#check @Skl.sm_sk
#check @Skl.sk_sl
#check @Skl.sk_proc
#check @Skl.sk_rd
#check @Skl.sm_proc
#check @Skl.cf_proc
#check @Skl.proc_eq_sap
#check @Skl.proc_sap
#check @Skl.sm_sap
#check @Skl.cf_sap
#check @Skl.rd_app
#check @Skl.sm_join
#check @Skl.cf_join
#check @Skl.scp_join
#check @Skl.tag_spec
#check @Skl.raise_spec
#check @Skl.cps_spec
#check @Skl.pwW_spec
#check @Skl.digs_spec
#check @Skl.sm_digs
#check @cp_rais
#check @rea_eq
#check @St_ok
#check @DD_leg
#check @prs_leg
#check @srcT_leg
#check @hp_cp
#check @cp_can
#check @cod_eq
#check @cod_total
#check @cod_lin
#check @kt_wo
#check @can_eq
#check @cLt_iff
#check @cov_clash
#check @Std.cE_std
#check @Std.can_std
#check @Std.prt_std
#check @Std.prs_std
#check @Std.cod_std
#check @Std.clt_std
end
/-! The library's parser on printed and on damaged tapes (written by `text.py`; the tapes are in `tapes.txt`). -/
section
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath.Above.Product
namespace TextCheck
def rd (s : String) : Pat := (s.splitOn " ").filterMap fun r => match r.splitOn "/" with
  | [a, m] => some (((a.splitOn ".").filterMap String.toNat?), m.toNat!)
  | _ => none
def shw : Mixed → String
  | .seed => "s"
  | .raise t => "r" ++ shw t
  | .move p q d ks w => "(" ++ shw p ++ shw q ++ "[" ++ String.join (List.ofFn fun i : Fin d => shw (ks i)) ++ "]" ++ ".".intercalate (w.map toString) ++ ")"
#eval show IO Unit from do
  let s ← IO.FS.readFile "/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/agents-2026-12-23/finite-paper/scratch/tapes.txt"
  let mut i := 0
  for l in s.splitOn "\n" do
    if l ≠ "" then
      let V := rd l
      let c := if decide (Mixed.Normal.standard (epsStep 5) V) then "1" else "0"
      IO.println s!"parse {i} {match Mixed.Parse.decode (epsStep 5) V with | none => "-" | some p => shw p} {c}"
      i := i + 1
end TextCheck
end
