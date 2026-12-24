-- Modified 2026-12-16 by PiHiker. The compressed tail is unpacked from low to high.
import ShrincsGolfCandidate.Match.Machine.RankRest
set_option debug.skipKernelTC true

namespace ShrincsGolfCandidate.S2769.Machine.RankBoot.Tail

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive
open DpBoot (read_away)

set_option maxRecDepth 9000
set_option maxHeartbeats 2200000

variable {im : Image} {pc : Word} {s t : MachineState}

theorem one (k : Op) : One im pc k := by
  cases k
  · exact one_spread
  · exact one_copy
  · exact one_clear

theorem preserved {k : Op} {a d e : Nat} (h : MemEqOutside [(d,e)] s t)
    (lo : e ≤ a) (hi : Enough k a 1) : k.value t a = k.value s a := by
  cases k with
  | clear => rfl
  | copy =>
    have b : a+8 ≤ MEMORY_BYTES := hi.2
    exact read_away h (by omega : a < MEMORY_BYTES) (.inr lo)
  | spread =>
    have b : a+4+8 ≤ MEMORY_BYTES := hi.2
    have hm : MEMORY_BYTES = 2^24 := rfl
    have eq : t.getMem (alignToDword (W (a+8))) = s.getMem (alignToDword (W (a+8))) := by
      apply h
      simp only [List.forall_mem_singleton,alignToDword_toNat,W,bv_ofNat_toNat_of_lt (by omega : a+8 < 2^64)]
      omega
    simp only [Op.value,read,MachineState.getWord32,eq]

def Written (k : Op) (a d n : Nat) (s t : MachineState) :=
  ∀ i < n, ∀ j, 8*j < k.pitch →
    t.getMem (W (d + k.pitch*i + 8*j)) = if j=0 then k.value s (a+k.inc*i) else 0

theorem repeat_run (k : Op) (hc : CodeAt im pc k.code) (n : Nat)
    {s : MachineState} {a d e : Nat}
    (hp : s.pc = if n=0 then pc+W (4*k.cost) else pc)
    (r : Args s a d e) (ha : Enough k a n)
    (hd : d%8=0) (len : d+k.pitch*n=e) (size : e ≤ MEMORY_BYTES)
    (below : e ≤ a) :
    ∃ t, Steps im s (k.cost*n) (k.cost*n) t ∧ t.pc = pc+W (4*k.cost) ∧
      Args t (a+k.inc*n) e e ∧ Written k a d n s t ∧ MemEqOutside [(d,e)] s t := by
  induction n generalizing a d s with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero] at len ⊢
    subst e
    simp only [if_true] at hp
    exact ⟨s,Steps.refl _,hp,r,fun _ hi => by omega,fun _ _ => rfl⟩
  | succ n ih =>
    rw [if_neg (Nat.succ_ne_zero n)] at hp
    rw [Nat.mul_succ] at len
    have h1 : Enough k a 1 := by
      unfold Enough at ha ⊢
      rw [Nat.mul_succ] at ha
      rw [Nat.mul_one]
      exact ⟨ha.1,by omega⟩
    have step := one (im:=im) (pc:=pc) k hc hp r h1 hd (by omega) size
    obtain ⟨u,su,up,ur,uw,uf⟩ := step
    have next : Enough k (a+k.inc) n := by
      unfold Enough at ha ⊢
      rw [Nat.mul_succ] at ha
      refine ⟨?_,by omega⟩
      cases k <;> simp [Op.inc] at ha ⊢ <;> omega
    have eq : d+k.pitch=e ↔ n=0 := by
      cases k <;> simp [Op.pitch] at len ⊢ <;> omega
    simp only [eq] at up
    have align : (d+k.pitch)%8=0 := by cases k <;> simp [Op.pitch] <;> omega
    obtain ⟨v,uv,vp,vr,vw,vf⟩ := ih up ur next align (by omega) (by omega)
    rw [Nat.mul_succ k.cost,Nat.add_comm (k.cost*n),Nat.mul_succ k.inc,
      show a+(k.inc*n+k.inc) = a+k.inc+k.inc*n by omega]
    refine ⟨v,su.trans uv,vp,vr,?_,?_⟩
    · rintro (_|i) hi j hj
      · rw [Nat.mul_zero,Nat.add_zero,Nat.mul_zero,Nat.add_zero,read_away vf (by omega) (by omega)]
        exact uw j hj
      · have ok : Enough k (a+k.inc+k.inc*i) 1 := by
          unfold Enough at next ⊢
          cases k <;> simp [Op.inc] at next ⊢ <;> omega
        rw [Nat.mul_succ,Nat.mul_succ,
           show d+(k.pitch*i+k.pitch)=d+k.pitch+k.pitch*i by omega,
           show a+(k.inc*i+k.inc)=a+k.inc+k.inc*i by omega,
           vw i (by omega) j hj,preserved uf (by omega) ok]
    · intro q hq
      simp only [List.forall_mem_singleton] at hq
      exact (vf q (by simp;omega)).trans (uf q (by simp;omega))

end ShrincsGolfCandidate.S2769.Machine.RankBoot.Tail
