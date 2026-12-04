import ShrincsGolfCandidate.BigRung.M.Main.SignForestState

namespace ShrincsGolfCandidate.BigRung.M.Main.SignStart

open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Rv (Reaches tailDw tailBit read128)
open ShrincsGolfCandidate.BigRung.Spec

attribute [local irreducible] Lib.Table.mem

private def Quiet (a : Word) : Prop := let x := a.toNat
  (32 ≤ x ∧ x < 64) ∨ (176 ≤ x ∧ x < 192) ∨ (232 ≤ x ∧ x < 256) ∨ (352 ≤ x ∧ x < 384) ∨
  (776 ≤ x ∧ x < 832) ∨ (1232 ≤ x ∧ x < 1280) ∨ (2064 ≤ x ∧ x < 5328) ∨
  (5336 ≤ x ∧ x < 5360) ∨ (16776288 ≤ x ∧ x < 16777216)

private theorem quiet_safe {a : Word} (h : Quiet a) : ¬ RandWrites a ∧ ¬ DSearch.Written a ∧ a ≠ 5328 := by
  unfold Quiet at h; dsimp only at h
  refine ⟨by unfold RandWrites; omega,?_,?_⟩
  · rintro (rfl | hn | hd)
    · revert h; decide
    · change 200 ≤ a.toNat ∧ a.toNat < 232 at hn; omega
    · change 1280 ≤ a.toNat ∧ a.toNat < 1352 at hd; omega
  · rintro rfl; revert h; decide

private theorem acceptedState {H sk msg n s v t} (hn : n < DIGEST_CUTOFF)
    (pre : DSearch.Pre (randomizer H sk msg) msg s) (rand : read128 s 2048 = randomizer H sk msg)
    (before : ∀ a, ¬ RandWrites a → s.getMem a = Lib.Table.mem (Sig.signInitial sk msg) a)
    (ok : DSearch.Ok Blocks.Sign.start.search H (randomizer H sk msg) msg s n v)
    (sp : t.getReg .x2 = v.getReg .x2) (low : tailDw t 0 = BitVec.ofNat 64 n)
    (store : ∀ a, a ≠ 5328 → t.getMem a = v.getMem a) :
    ForestInv H sk (randomizer H sk msg) n (H (digestInput (randomizer H sk msg) msg n)) 0 t := by
  have original (a : Word) (ha : Quiet a) : t.getMem a = Lib.Table.mem (Sig.signInitial sk msg) a := by
    obtain ⟨hr,hd,hs⟩ := quiet_safe ha; rw [store _ hs,ok.mem _ hd,before _ hr]
  have clean (a : Word) (hq : Quiet a) (ha : 64 ≤ a.toNat) (hb : a.toNat < 16776192) : t.getMem a = 0 :=
    (original a hq).trans ((Lib.Table.frame _ a hb).trans (Sig.sign_zero sk msg a ha (by
      change a.toNat < 16776288; omega)))
  have ztail (j : ℕ) (hl : 1 ≤ j) (hh : j < 4) : tailDw t j = 0 := by
    apply clean <;> simp only [Quiet, BitVec.toNat_ofNat, show Rv.TAIL.base = 5328 from rfl,
      show Rv.DATA.base = 16776288 from rfl] <;> omega
  have ix := ok.idx
  refine ⟨⟨?_,fun j hj => False.elim (Nat.not_lt_zero _ hj),?_⟩,
    sp.trans ((ok.regs _ (by decide)).trans pre.sp),⟨(digestIndex _).isLt,?_,?_,?_,?_,?_,?_,?_⟩,
    ?_,?_,?_,?_,fun j hj => False.elim (Nat.not_lt_zero _ hj)⟩
  · change t.getMem 2056 ++ t.getMem 2048 = randomizer H sk msg
    rw [store _ (by decide), store _ (by decide), ok.mem 2056 (by unfold DSearch.Written; decide),
      ok.mem 2048 (by unfold DSearch.Written; decide)]; exact rand
  · intro b hb _; unfold Rv.tailBit
    by_cases small : b < 64
    · rw [Nat.div_eq_of_lt small,Nat.mod_eq_of_lt small,low,BitVec.getLsbD_ofNat]; simp [small]
    · rw [ztail _ (by omega) (by omega),highCounterBit hn (by omega)]; exact BitVec.getLsbD_zero
  · rw [store _ (by decide)]; exact ix
  · refine Lib.Table.loaded _ t (Image.initial_stored .sign (sk,msg) (by decide)).1 (fun j hj => original _ ?_)
    simp only [Quiet,BitVec.toNat_ofNat,show Rv.DATA.base = 16776288 from rfl]; omega
  · intro j; rw [original, Lib.Table.frame]; exact Sig.sign_sk sk msg j j.isLt
    · have := j.isLt; simp only [BitVec.toNat_ofNat]; omega
    · have := j.isLt; simp only [Quiet,BitVec.toNat_ofNat]; omega
  any_goals solve | intro j hj; apply clean <;> simp only [Quiet,BitVec.toNat_ofNat,show Rv.DATA.base = 16776288 from rfl] <;> omega
  · intro j; rw [store]; exact ok.ct j
    fin_cases j <;> decide
  · intro j; rw [store]; exact ok.rho j
    fin_cases j <;> decide
  · intro j; have := j.isLt; apply clean <;> simp only [Quiet,BitVec.toNat_ofNat,show Rv.DATA.base = 16776288 from rfl] <;> omega
  · intro a hl hh; apply clean <;> (try simp only [Quiet,show Rv.DATA.base = 16776288 from rfl]) <;> omega

theorem signPrefix (H : Hash) (sk : SecretKey) (msg : Message) :
    let R := randomizer H sk msg
    ∃ t k cy, Reaches H Image.signImage (Sig.signInitial sk msg) t k cy
        (randQuery sk msg :: qtrace H (digestProg R msg)) ∧ k ≤ 2^33 + 894 ∧ cy ≤ 2^34 + 1300 ∧
      ((eval H (digestProg R msg) = none ∧ LSearch.Fail (image := Image.signImage) t) ∨
       ∃ n < DIGEST_CUTOFF, let d := H (digestInput R msg n)
         eval H (digestProg R msg) = some (n, fieldsOf d) ∧ Admissible d ∧
         t.pc = Blocks.Sign.start.search.entry + 200 ∧ t.getReg .x8 = 0 ∧ ForestInv H sk R n d 0 t) := by
  intro R
  obtain ⟨s,r,pc,ctr,pre,rand,before⟩ := prologue H sk msg
  obtain ⟨v,k,cy,searchRun,ks,cs,h⟩ := digest_bounded Blocks.Sign.start.search H R msg s pre pc ctr
  rcases h with fail | ⟨n,hn,value,admit,ok⟩
  · exact ⟨_,_,_,(r.trans searchRun).of_eq rfl rfl rfl,by omega,by omega,.inl fail⟩
  · have zero : tailDw v 0 = 0 := by
      change v.getMem 5328 = 0
      rw [ok.mem _ (by unfold DSearch.Written; decide),before _ (by unfold RandWrites; decide),
        Lib.Table.frame _ _ (by decide)]
      exact Sig.sign_tail_zero sk msg 0 (by decide)
    obtain ⟨t,put,pc',ix,sp,low,mem⟩ := storeCounter Blocks.Sign.start H v n ok.pc ok.ctr zero
    exact ⟨_,_,_,((r.trans searchRun).trans put).of_eq rfl rfl (by simp),by omega,by omega,
      .inr ⟨n,hn,value,admit,pc',ix,acceptedState hn pre rand before ok sp low mem⟩⟩

end ShrincsGolfCandidate.BigRung.M.Main.SignStart

#print axioms ShrincsGolfCandidate.BigRung.M.Main.SignStart.signPrefix
