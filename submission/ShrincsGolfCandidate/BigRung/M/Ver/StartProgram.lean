import ShrincsGolfCandidate.BigRung.M.Ver.StartDigest
import ShrincsGolfCandidate.BigRung.M.Ver.StartRoot

namespace ShrincsGolfCandidate.BigRung.M.Ver.Start

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open Spec (SigFlat frozen Admissible digestIndex)

def afterDigest (v : Inputs) (flat : SigFlat) (d : BitVec 256) : Spec.Prog Bool :=
  if Admissible d then forestProg flat d >>= afterForest v flat (digestIndex d).toNat else pure false

theorem verify_good (v : Inputs) (flat : SigFlat) (hu : Spec.unpack v.sig = some flat) :
    Spec.verify frozen v.msg v.pk v.sig = Spec.ask (mdigInput v flat) >>= afterDigest v flat := by
  unfold Spec.verify; erw [Spec.decodeSig_bridge v.sig, hu]; simp only [Option.map_some]
  congr 1; funext d; rw [Spec.parseDigest_bridge]; unfold afterDigest
  by_cases hd : Admissible d
  · rw [if_pos hd, if_pos hd]; rfl
  · rw [if_neg hd, if_neg hd]

theorem verify_bad (v : Inputs) (hu : Spec.unpack v.sig = none) : Spec.verify frozen v.msg v.pk v.sig = pure false := by
  unfold Spec.verify; erw [Spec.decodeSig_bridge v.sig, hu]; rfl

variable {im : Riscv.Image} (B : Blocks im) (htree : TreeHyp im B.vtree) (H : Hash)
include htree

theorem contract (v : Inputs) (entry : v.init.pc = B.entry) :
    Finish B H v.init 661761 (Spec.verify frozen v.msg v.pk v.sig) := by
  obtain ⟨p, sp, pp, pad, base, psp, pm⟩ := B.pad v.init entry
  have kp : Keep v p := Keep.init v psp pm
  have branch := B.padding p pp
  have valid := (Sig.verify_sigWords v.msg v.pk v.sig).padding_ok
  cases hu : Spec.unpack v.sig with
  | none =>
    rw [verify_bad v hu]
    have bad : Rv.tailDw v.init 3 >>> 62 ≠ 0 := by intro hz; have e := valid.mp hz; rw [hu] at e; cases e
    rw [if_pos (show p.getReg .x6 ≠ p.getReg .x0 from fun eq => bad (pad ▸ eq))] at branch
    exact (Finish.pre (Run.steps_le (b := 988) (sp.trans branch) (by norm_num) (by norm_num)) (finish_no B rfl)).le
      (by decide)
  | some flat =>
    rw [verify_good v flat hu]
    have ok : Rv.tailDw v.init 3 >>> 62 = 0 := valid.mpr (by rw [hu]; rfl)
    rw [if_neg (not_not_intro (show p.getReg .x6 = p.getReg .x0 from pad.trans ok))] at branch
    obtain ⟨t, run, pt, kt, ret, dt⟩ := digest_run B H flat hu (p.setPC (B.entry + 20)) rfl (kp.pc _) base
    have front : Run H im v.init t 1391 (Spec.qtrace H (Spec.ask (mdigInput v flat))) :=
      (Run.steps_le (b := 988) (sp.trans branch) (by norm_num) (by norm_num)).cat run
    apply Finish.bind (d := 660370) (p := Spec.ask (mdigInput v flat)) front
    rw [Spec.eval_ask]; unfold afterDigest
    have br := B.parsed t pt
    by_cases hd : Admissible (H (mdigInput v flat))
    · rw [if_pos hd]; rw [if_pos hd] at ret
      rw [if_neg (not_not_intro (show t.getReg .x10 = t.getReg .x0 from ret))] at br
      exact Finish.pre (Run.steps br) (after_admit B H htree flat hu _ hd (t.setPC (B.entry+124)) rfl (kt.pc _) ((dt hd).move (fun _ _ => rfl)))
    · rw [if_neg hd]; rw [if_neg hd] at ret
      have ne : t.getReg .x10 ≠ t.getReg .x0 := by rw [ret]; exact (by decide : (1 : Word) ≠ 0)
      rw [if_pos ne] at br
      exact (Finish.pre (Run.steps br) (finish_no B rfl)).le (by decide)

end ShrincsGolfCandidate.BigRung.M.Ver.Start

#print axioms ShrincsGolfCandidate.BigRung.M.Ver.Start.contract
