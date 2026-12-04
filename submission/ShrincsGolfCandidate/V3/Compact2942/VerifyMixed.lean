import ShrincsGolfCandidate.V3.Compact2942.VerifyGridRoute
import ShrincsGolfCandidate.V3.Compact2942.Counters

namespace ShrincsGolfCandidate.V3.Compact2942.VerifyMixed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon
open VerifyBars (W)
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def field (x : Word) : Word := (x <<< (16:Nat)) >>> (30:Nat)
private def U (w : Word) (d : Nat) := rv64_divu w (W d)
private def R (w : Word) (d : Nat) := rv64_remu w (W d)

private theorem u_nat (w : Word) (d : Nat) (hp : 0<d) (hl : d<2^64) : (U w d).toNat=w.toNat/d :=
  wordDiv_toNat _ _ hp hl
private theorem r_nat (w : Word) (d : Nat) (hp : 0<d) (hl : d<2^64) : (R w d).toNat=w.toNat%d :=
  wordRem_toNat _ _ hp hl
private theorem literal (w : Word) (v : Nat) (hv : w.toNat = v) : w = W v :=
  hv ▸ (BitVec.ofNat_toNat 64 w).symm

structure MidRegs (s : MachineState) (u : Nat) : Prop where
  m0 : s.getReg .x20=W (u%50)
  m1 : s.getReg .x21=W (u/50%53)
  m2 : s.getReg .x22=W (u/2650%58)
  m3 : s.getReg .x23=W (u/153700%19)

structure Words (s : MachineState) (x y z t : Word) : Prop where
  w0 : s.getReg .x8=x
  w1 : s.getReg .x9=y
  w2 : s.getReg .x18=z
  w3 : s.getReg .x19=t

def saved : List Reg := [.x1,.x2,.x3,.x4,.x15,.x16,.x17]
def Saves (s t : MachineState) : Prop := ∀ r ∈ saved,t.getReg r=s.getReg r

theorem start (s : MachineState) (p : Counters.Packed) (m : field (s.getMem 0xbf8) = W p.mixed.toNat) :
    let t := VerifyBlocks.initial.res.toState s
    t.pc = (if Counters.valid p then 0x1fc4 else 0x2314) ∧
      t.getReg .x27=W (p.mixed.toNat/2920300) ∧ MidRegs t p.mixed.toNat ∧
      Words t (s.getMem 0xbe0) (s.getMem 0xbe8) (s.getMem 0xbf0) (s.getMem 0xbf8) ∧
      (∀ a,t.getMem a=s.getMem a) ∧ Saves s t := by
  intro t
  let x := field (s.getMem 0xbf8)
  have val : x.toNat=p.mixed.toNat := by
    rw [show x=W p.mixed.toNat from m]
    exact Nat.mod_eq_of_lt (p.mixed.isLt.trans (by decide))
  let x1 := U x 50
  let x2 := U x1 53
  let x3 := U x2 58
  let x4 := U x3 19
  have v1 : x1.toNat=p.mixed.toNat/50 := (u_nat _ _ (by decide) (by decide)).trans (congrArg (·/50) val)
  have v2 : x2.toNat=p.mixed.toNat/2650 := by
    rw [show x2.toNat=x1.toNat/53 from u_nat _ _ (by decide) (by decide),v1,Nat.div_div_eq_div_mul]
  have v3 : x3.toNat=p.mixed.toNat/153700 := by
    rw [show x3.toNat=x2.toNat/58 from u_nat _ _ (by decide) (by decide),v2,Nat.div_div_eq_div_mul]
  have v4 : x4.toNat=p.mixed.toNat/2920300 := by
    rw [show x4.toNat=x3.toNat/19 from u_nat _ _ (by decide) (by decide),v3,Nat.div_div_eq_div_mul]
  refine ⟨?_,literal x4 _ v4,⟨?_,?_,?_,?_⟩,⟨rfl,rfl,rfl,rfl⟩,fun _=>rfl,?_⟩
  · change (if !decide (x4.toNat<3876) then (0x2314:Word) else 0x1fc4) = _
    rw [v4]
    by_cases live : Counters.valid p
    · rw [if_pos live,if_neg (by simp [Counters.valid] at live; simp [live])]
    · rw [if_neg live,if_pos (by simp [Counters.valid] at live; simp [live])]
  · exact literal (R x 50) _ ((r_nat _ _ (by decide) (by decide)).trans (congrArg (·%50) val))
  · exact literal (R x1 53) _ ((r_nat _ _ (by decide) (by decide)).trans (congrArg (·%53) v1))
  · exact literal (R x2 58) _ ((r_nat _ _ (by decide) (by decide)).trans (congrArg (·%58) v2))
  · exact literal (R x3 19) _ ((r_nat _ _ (by decide) (by decide)).trans (congrArg (·%19) v3))
  · intro reg h
    simp only [saved,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem grid (s : MachineState) (p : Counters.Packed) (good : Counters.valid p) (pc : s.pc=0x1fc4)
    (rank : s.getReg .x27=W (p.mixed.toNat/2920300)) (mid : MidRegs s p.mixed.toNat)
    (x y z w : Word) (init : Words s x y z w) :
    let v := VerifyGridRoute.values (Colex.decode (p.mixed.toNat/2920300))
    ∃ k c t, k≤450 ∧ c≤780 ∧ Steps VerifyImage.image s k c t ∧ t.pc=0x2054 ∧
      (t.getReg .x26=W v.d ∧ t.getReg .x25=W v.c ∧ t.getReg .x24=W v.b ∧ t.getReg .x27=W v.a) ∧
      MidRegs t p.mixed.toNat ∧ Words t x y z w ∧ (∀ a,t.getMem a=s.getMem a) ∧ Saves s t := by
  obtain ⟨k,c,t,bk,bc,path,ht,rd,rc,rb,ra,mem,reg⟩ := VerifyGridRoute.route _ good s pc rank
  refine ⟨k,c,t,bk,bc,path,ht,⟨rd,rc,rb,ra⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,mem,?_⟩
  · exact (reg _ (by decide)).trans mid.m0
  · exact (reg _ (by decide)).trans mid.m1
  · exact (reg _ (by decide)).trans mid.m2
  · exact (reg _ (by decide)).trans mid.m3
  · exact (reg _ (by decide)).trans init.w0
  · exact (reg _ (by decide)).trans init.w1
  · exact (reg _ (by decide)).trans init.w2
  · exact (reg _ (by decide)).trans init.w3
  · intro r h
    simp only [saved,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact reg _ (by decide)
end ShrincsGolfCandidate.V3.Compact2942.VerifyMixed
