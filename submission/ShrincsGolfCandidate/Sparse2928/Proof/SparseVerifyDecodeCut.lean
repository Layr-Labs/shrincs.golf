import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeBlocks
import ShrincsGolfCandidate.Sparse2928.Proof.SparseDigestGate
namespace ShrincsGolfCandidate.Sparse2928.VerifyDecodeCut
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon VerifyDecodeBlocks
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

def value (w0 w1 w2 w3 : Word) : Nat :=
  w0.toNat + 2^64*w1.toNat + 2^128*w2.toNat + 2^192*w3.toNat

def cap0 : Word := 0x0
def cap1 : Word := 0x1c1d64fd00000000
def cap2 : Word := 0x2af2667030b60581
def cap3 : Word := 0x86e8b6c2412e

def lex (w1 w2 w3 : Word) : Prop := w3.toNat<cap3.toNat ∨ w3=cap3 ∧ (w2.toNat<cap2.toNat ∨ w2=cap2 ∧ w1.toNat<cap1.toNat)
theorem lex_iff (w0 w1 w2 w3 : Word) : lex w1 w2 w3 ↔ value w0 w1 w2 w3 < DigestGate.limit := by
  have lim : DigestGate.limit=931107964845509976046079468369737247819602487681409570454896640000000000 := by decide +kernel
  rw [lim]
  unfold lex value
  simp only [←BitVec.toNat_inj]
  change (_ < 148334056718638 ∨ _ = 148334056718638 ∧ (_<3094648525996557697 ∨ _=3094648525996557697 ∧ _<2025886445176094720)) ↔ _
  have h0:=w0.isLt;have h1:=w1.isLt;have h2:=w2.isLt;have h3:=w3.isLt
  omega

structure TableReady (s : MachineState) : Prop where
  c3 : (s.getReg .x6)=cap3
  c2 : (s.getMem 0xfffe18)=cap2
  c1 : (s.getMem 0xfffe10)=cap1
  c0 : (s.getMem 0xfffe08)=cap0
def Frame (s t : MachineState) : Prop :=
  (∀ r : Reg, r∉[.x6,.x7,.x10,.x28,.x29,.x30] → t.getReg r=s.getReg r) ∧ t.mem=s.mem

private theorem frame_gate3 (s : MachineState) (sp : s.getReg .x2=0xffea00) :
    Frame s (gate3.res.toState s) := by
  constructor
  · intro r h
    cases r <;> first | rfl | exact sp.symm | exact False.elim (h (by decide))
  · rfl

private theorem frame_greater3 (s : MachineState) (sp : s.getReg .x2=0xffea00) :
    Frame s (greater3.res.toState s) := by
  constructor
  · intro r h
    cases r <;> first | rfl | exact sp.symm | exact False.elim (h (by decide))
  · rfl

private theorem frame_load2 (s : MachineState) (sp : s.getReg .x2=0xffea00) :
    Frame s (load2.res.toState s) := by
  constructor
  · intro r h
    cases r <;> first | rfl | exact sp.symm | exact False.elim (h (by decide))
  · rfl

private theorem frame_greater2 (s : MachineState) (sp : s.getReg .x2=0xffea00) :
    Frame s (greater2.res.toState s) := by
  constructor
  · intro r h
    cases r <;> first | rfl | exact sp.symm | exact False.elim (h (by decide))
  · rfl

private theorem frame_load1 (s : MachineState) (sp : s.getReg .x2=0xffea00) :
    Frame s (load1.res.toState s) := by
  constructor
  · intro r h
    cases r <;> first | rfl | exact sp.symm | exact False.elim (h (by decide))
  · rfl

private theorem frame_greater1 (s : MachineState) (sp : s.getReg .x2=0xffea00) :
    Frame s (greater1.res.toState s) := by
  constructor
  · intro r h
    cases r <;> first | rfl | exact sp.symm | exact False.elim (h (by decide))
  · rfl

private theorem frame_guard0 (s : MachineState) (sp : s.getReg .x2=0xffea00) :
    Frame s (guard0.res.toState s) := by
  constructor
  · intro r h
    cases r <;> first | rfl | exact sp.symm | exact False.elim (h (by decide))
  · rfl

theorem gate (s : MachineState) (pc : s.pc=0x11c0) (sp : s.getReg .x2=0xffea00)
    (table : TableReady s) :
    ∃ k c t, Steps Images.verifyImage s k c t ∧ k≤34 ∧ c≤34 ∧ Frame s t ∧
      (if value (s.getMem 0xffea08) (s.getMem 0xffea10) (s.getMem 0xffea18) (s.getReg .x17) < DigestGate.limit
       then t.pc=0x11fc else t.pc=0x1420 ∧ t.getReg .x10=0) := by
  have gate3T := gate3_steps s pc sp
  have branch3 : (gate3.res.toState s).pc=if (s.getReg .x17).toNat<cap3.toNat then 0x11fc else 0x11c4 := by
    change (if (s.getReg .x17).ult (s.getReg .x6) then _ else _) = _
    rw [table.c3,BitVec.ult_eq_decide]
    simp [E.eval]
  by_cases less3 : (s.getReg .x17).toNat<cap3.toNat
  · have path := branch3.trans (if_pos less3)
    have determined : lex (s.getMem 0xffea10) (s.getMem 0xffea18) (s.getReg .x17) := by
      unfold lex
      simp only [←BitVec.toNat_inj]
      omega
    refine ⟨_,_,_,gate3T,by decide,by decide,frame_gate3 s sp,?_⟩
    rw [if_pos ((lex_iff (s.getMem 0xffea08) _ _ _).mp determined)]
    exact path
  · have path := branch3.trans (if_neg less3)
    have after := gate3T.trans (setup_steps s path)
    have cmp := after.trans (greater3_steps s rfl)
    have test : (greater3.res.toState s).pc=if cap3.toNat<(s.getReg .x17).toNat then 0x1420 else 0x11e4 := by
      change (if (s.getReg .x6).ult (s.getReg .x17) then _ else _) = _
      rw [table.c3,BitVec.ult_eq_decide]
      simp [E.eval]
    by_cases big3 : cap3.toNat<(s.getReg .x17).toNat
    · have dest := test.trans (if_pos big3)
      have determined : ¬lex (s.getMem 0xffea10) (s.getMem 0xffea18) (s.getReg .x17) := by
        unfold lex
        simp only [←BitVec.toNat_inj]
        omega
      refine ⟨_,_,_,cmp,by decide,by decide,frame_greater3 s sp,?_⟩
      rw [if_neg (fun h => determined ((lex_iff (s.getMem 0xffea08) _ _ _).mpr h))]
      exact ⟨dest,rfl⟩
    · have dest := test.trans (if_neg big3)
      have load2T := cmp.trans (load2_steps s dest)
      have branch2 : (load2.res.toState s).pc=if (s.getMem 0xffea18).toNat<cap2.toNat then 0x11fc else 0x11dc := by
        change (if !((s.getMem 0xffea18).ult (s.getMem 0xfffe18)) then _ else _) = _
        rw [table.c2,BitVec.ult_eq_decide]
        simp only [Bool.not_eq_true',decide_eq_false_iff_not,ite_not,E.eval] <;> rfl
      by_cases less2 : (s.getMem 0xffea18).toNat<cap2.toNat
      · have path := branch2.trans (if_pos less2)
        have determined : lex (s.getMem 0xffea10) (s.getMem 0xffea18) (s.getReg .x17) := by
          unfold lex
          simp only [←BitVec.toNat_inj]
          omega
        refine ⟨_,_,_,load2T,by decide,by decide,frame_load2 s sp,?_⟩
        rw [if_pos ((lex_iff (s.getMem 0xffea08) _ _ _).mp determined)]
        exact path
      · have path := branch2.trans (if_neg less2)
        have after := load2T.trans (guard2_steps s path)
        have cmp := after.trans (greater2_steps s rfl)
        have test : (greater2.res.toState s).pc=if cap2.toNat<(s.getMem 0xffea18).toNat then 0x1420 else 0x11e4 := by
          change (if (s.getMem 0xfffe18).ult (s.getMem 0xffea18) then _ else _) = _
          rw [table.c2,BitVec.ult_eq_decide]
          simp [E.eval]
        by_cases big2 : cap2.toNat<(s.getMem 0xffea18).toNat
        · have dest := test.trans (if_pos big2)
          have determined : ¬lex (s.getMem 0xffea10) (s.getMem 0xffea18) (s.getReg .x17) := by
            unfold lex
            simp only [←BitVec.toNat_inj]
            omega
          refine ⟨_,_,_,cmp,by decide,by decide,frame_greater2 s sp,?_⟩
          rw [if_neg (fun h => determined ((lex_iff (s.getMem 0xffea08) _ _ _).mpr h))]
          exact ⟨dest,rfl⟩
        · have dest := test.trans (if_neg big2)
          have load1T := cmp.trans (load1_steps s dest)
          have branch1 : (load1.res.toState s).pc=if (s.getMem 0xffea10).toNat<cap1.toNat then 0x11fc else 0x11dc := by
            change (if !((s.getMem 0xffea10).ult (s.getMem 0xfffe10)) then _ else _) = _
            rw [table.c1,BitVec.ult_eq_decide]
            simp only [Bool.not_eq_true',decide_eq_false_iff_not,ite_not,E.eval] <;> rfl
          by_cases less1 : (s.getMem 0xffea10).toNat<cap1.toNat
          · have path := branch1.trans (if_pos less1)
            have determined : lex (s.getMem 0xffea10) (s.getMem 0xffea18) (s.getReg .x17) := by
              unfold lex
              simp only [←BitVec.toNat_inj]
              omega
            refine ⟨_,_,_,load1T,by decide,by decide,frame_load1 s sp,?_⟩
            rw [if_pos ((lex_iff (s.getMem 0xffea08) _ _ _).mp determined)]
            exact path
          · have path := branch1.trans (if_neg less1)
            have after := load1T.trans (guard1_steps s path)
            have cmp := after.trans (greater1_steps s rfl)
            have test : (greater1.res.toState s).pc=if cap1.toNat<(s.getMem 0xffea10).toNat then 0x1420 else 0x11e4 := by
              change (if (s.getMem 0xfffe10).ult (s.getMem 0xffea10) then _ else _) = _
              rw [table.c1,BitVec.ult_eq_decide]
              simp [E.eval]
            by_cases big1 : cap1.toNat<(s.getMem 0xffea10).toNat
            · have dest := test.trans (if_pos big1)
              have determined : ¬lex (s.getMem 0xffea10) (s.getMem 0xffea18) (s.getReg .x17) := by
                unfold lex
                simp only [←BitVec.toNat_inj]
                omega
              refine ⟨_,_,_,cmp,by decide,by decide,frame_greater1 s sp,?_⟩
              rw [if_neg (fun h => determined ((lex_iff (s.getMem 0xffea08) _ _ _).mpr h))]
              exact ⟨dest,rfl⟩
            · have dest := test.trans (if_neg big1)
              have load0T := cmp.trans (load0_steps s dest)
              have branch0 : (load0.res.toState s).pc=if (s.getMem 0xffea08).toNat<cap0.toNat then 0x11fc else 0x11dc := by
                change (if !((s.getMem 0xffea08).ult (s.getMem 0xfffe08)) then _ else _) = _
                rw [table.c0,BitVec.ult_eq_decide]
                simp only [Bool.not_eq_true',decide_eq_false_iff_not,ite_not,E.eval] <;> rfl
              have not0 : ¬(s.getMem 0xffea08).toNat<cap0.toNat := by change ¬ _ < 0;omega
              have p := branch0.trans (if_neg not0)
              have g := load0T.trans (guard0_steps s p)
              have determined : ¬lex (s.getMem 0xffea10) (s.getMem 0xffea18) (s.getReg .x17) := by
                unfold lex
                simp only [←BitVec.toNat_inj]
                omega
              refine ⟨_,_,_,g,by decide,by decide,frame_guard0 s sp,?_⟩
              rw [if_neg (fun h => determined ((lex_iff (s.getMem 0xffea08) _ _ _).mpr h))]
              exact ⟨rfl,rfl⟩

end ShrincsGolfCandidate.Sparse2928.VerifyDecodeCut
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyDecodeCut.gate
