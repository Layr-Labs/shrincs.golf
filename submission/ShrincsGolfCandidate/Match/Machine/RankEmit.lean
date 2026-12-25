-- Modified 2026-12-16 by PiHiker. Expand a run without changing the unread suffix.
import ShrincsGolfCandidate.Match.Machine.RankRun
set_option debug.skipKernelTC true

namespace ShrincsGolfCandidate.S2769.Machine.RankBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

variable {im : Image} {pc : Word} {s t : MachineState}

theorem emit {a d e n : Nat} {v : Cell} (h : Loop im pc)
    (hp : s.pc = pc+52) (r : Run s a e d n v) (hd : d%4=0)
    (hb : d+4*(n+1) ≤ MEMORY_BYTES) (hn : n < 16) :
    ∃ t, Steps im s (4*(n+1)) (4*(n+1)) t ∧ t.pc = pc+68 ∧
      Cursor t a e (d+4*(n+1)) ∧ Stream t d (List.replicate (n+1) v) ∧
      Frame d (d+4*(n+1)) s t := by
  induction n generalizing s d with
  | zero =>
    obtain ⟨t,st,tp,tr,_,_,v0,f⟩ := write_once h hp r hd (by omega) hn
    refine ⟨t,st,tp,tr,?_,f⟩
    rw [List.replicate_succ,Stream.cons]
    exact ⟨v0,fun _ hi => by simp at hi⟩
  | succ n ih =>
    obtain ⟨u,su,up,ur,uv,un,v0,fr⟩ := write_once h hp r hd (by omega) hn
    rw [if_neg (Nat.succ_ne_zero n)] at up
    have nu : u.getReg .x6 = W n := by
      rw [un, W, W, BitVec.ofNat_add,BitVec.add_assoc]
      exact BitVec.add_zero _
    obtain ⟨t,ut,tp,tr,td,tm⟩ := ih up ⟨ur,uv,nu⟩ (by omega) (by omega) (by omega)
    have last : d+4*(n.succ+1)=d+4+4*(n+1) := by omega
    rw [last,show 4*(n.succ+1) = 4+4*(n+1) by omega]
    refine ⟨t,su.trans ut,tp,tr,?_,fr.link tm (by omega) (by omega)⟩
    rw [List.replicate_succ,Stream.cons]
    exact ⟨(tm.slot d hd (by omega) (by omega)).trans v0,td⟩

private theorem eqEnd {a e : Nat} (ha : a ≤ e) (he : e ≤ MEMORY_BYTES) :
    W (a+256) = W (e+256) ↔ a = e := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  rw [← BitVec.toNat_inj,W,W,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]; omega

theorem next_run {a e d : Nat} (h : Loop im pc)
    (hp : s.pc = pc+68) (r : Cursor s a e d) (ha : a ≤ e) (he : e ≤ MEMORY_BYTES) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = (if a=e then pc+72 else pc) ∧
      Cursor t a e d ∧ ∀ q, t.getMem q = s.getMem q := by
  have step := symRun_reloc againBlock rfl h.test s hp trivial
  let p := againBlock.res.pc.eval s + (pc+68-0x1000#64)
  let t := againBlock.res.st.toState s p
  refine ⟨t,step,?_,⟨r.src,r.stop,r.dst,r.endCount⟩,fun _ => rfl⟩
  dsimp only [t,SymState.toState_pc,p]
  simp only [againBlock.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,r.src,r.stop,eqEnd ha he]
  split_ifs
  · exact bv_reloc_off pc 68#64 4100#64 72#64 rfl
  · exact (bv_reloc_off pc 68#64 4028#64 0#64 rfl).trans (BitVec.add_zero pc)

open Pairs

/-- The halfword stream is consumed low to high. A margin beyond the last
store keeps even an unaligned next halfword's whole backing word intact. -/
theorem one {a d e : Nat} {x : Token} (h : Loop im pc) (hp : s.pc = pc)
    (r : Cursor s a e d) (ha : a%2=0) (hd : d%4=0) (he : e%2=0)
    (hs : a+2 ≤ e) (hb : d+4*(copies x).length+8 ≤ a+2) (hz : e+256 ≤ MEMORY_BYTES)
    (hx : s.getHalfword (W a) = x) (dict : Table s e) :
    ∃ t, Steps im s (14+4*(copies x).length) (14+4*(copies x).length) t ∧
      t.pc = (if a+2=e then pc+72 else pc) ∧
      Cursor t (a+2) e (d+4*(copies x).length) ∧ Stream t d (copies x) ∧
      Frame d (d+4*(copies x).length) s t := by
  rw [copies,List.length_replicate] at hb ⊢
  obtain ⟨u,su,up,ur,um⟩ := load_cell h hp r ha (by omega) he hz hx dict
  obtain ⟨v,uv,vp,vr,vd,vm⟩ := emit h up ur hd (by omega) (count_bound x)
  obtain ⟨t,vt,tp,tr,tm⟩ := next_run h vp vr hs (by omega)
  rw [show 14+4*(count x+1)=13+4*(count x+1)+1 by omega]
  refine ⟨t,(su.trans uv).trans vt,tp,tr,?_,?_⟩
  · intro i hi
    simp only [read,MachineState.getWord32,tm]
    exact vd i hi
  · exact ((Frame.unchanged um).link vm (by omega) (by omega)).link
      (Frame.unchanged tm) (by omega) (by omega)

theorem expand_le (xs : List Token) : xs.length ≤ (plain xs).length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [plain,List.flatMap_cons,List.length_append,copies,List.length_replicate,
      List.length_cons] at *
    omega

end ShrincsGolfCandidate.S2769.Machine.RankBoot
