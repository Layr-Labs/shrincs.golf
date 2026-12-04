import ShrincsGolfCandidate.Bgs4.Machine.WidthRoutedWots
import ShrincsGolfCandidate.Bgs4.Machine.WidthSignEmit
import ShrincsGolfCandidate.Bgs4.Machine.WidthEmitFrame
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthRoute
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base WidthEmit
set_option maxRecDepth 16000
set_option maxHeartbeats 900000

def signEffect : Effect := fun s i fs t => ∀ a,t.getByte a =
  if 0x2001d+i≤a.toNat ∧ a.toNat<0x2001d+i+fs.length then
    BitVec.ofNat 8 (fs.getD (a.toNat-(0x2001d+i)) false).toNat else s.getByte a

def verifyEffect : Effect := fun s i fs t =>
  ∃ m : Word, bits fs.length m = fs ∧ t.getMem = runMem fs.length s.getMem (BitVec.ofNat 64 i) m

def verCursor (s : MachineState) := (counter s.getMem).toNat

theorem verCursor_mem (s t : MachineState) (h : t.getMem 0x20020#64=s.getMem 0x20020#64) :
    verCursor t=verCursor s := by simp only [verCursor,counter,h]

theorem signEmitter : Emitter true (fun _ => 0) signEffect := by
  intro i n m s pos bound _ pc idx mask len
  have loaded : CodeAt (image true) 0x2798#64 WidthSignEmit.code := CodeAt.of_take (by decide) (by decide) (by decide) (by decide)
  obtain ⟨t,st,ret,advance,_,_,regs,frame,each⟩ :=
    WidthSignEmit.emit loaded n i m s pos bound pc idx mask len
  refine ⟨_,t,by omega,st,ret,advance,regs.mono (by decide),?_,Nat.zero_le _,?_⟩
  · intro a out
    apply frame a
    intro rng member
    simp only [WidthSignEmit.range,List.mem_singleton] at member
    subst rng
    have := out (0x20000,0x200d8) (by decide)
    dsimp at *;omega
  · intro a
    rw [each]
    simp only [bits,List.length_ofFn,WidthSignEmit.byte]
    split
    · rename_i h
      simp [List.getD_eq_getElem?_getD,show a.toNat-(0x2001d+i)<n by omega]
    · rfl

private theorem block_valid : ∀ i : Fin 184,
    3040 ≤ (blockAt 3040#64 (BitVec.ofNat 64 i.val)).toNat ∧
    (blockAt 3040#64 (BitVec.ofNat 64 i.val)).toNat < 3064 := by decide

private theorem run_frame (n : Nat) (m0 : Mem) (i : Nat) (v : Word)
    (size : i+n≤184) (bound : (counter m0).toNat ≤ i) :
    let fm := runMem n m0 (BitVec.ofNat 64 i) v
    (counter fm).toNat ≤ i+n ∧ ∀ a,(∀ p∈emitMem,a.toNat<p.1 ∨ p.2≤a.toNat) → fm a=m0 a := by
  induction n generalizing i v m0 with
  | zero => exact ⟨bound,fun _ _ => rfl⟩
  | succ n ih =>
    let m1 := stepMem m0 (BitVec.ofNat 64 i) v
    have inc : (counter m1).toNat ≤ i+1 := by
      rw [show (counter m1).toNat=(counter m0).toNat+(wid v).toNat from
        counter_step _ _ _ (by rw [BitVec.toNat_ofNat];omega) (by omega),wid_bit]
      split <;> simp <;> omega
    have fr : ∀ a,(∀ p∈emitMem,a.toNat<p.1 ∨ p.2≤a.toNat) → m1 a=m0 a := by
      intro a ha
      have b := block_valid ⟨i,by omega⟩
      have b0 := ha (3040,3064) (by decide)
      have b1 := ha (0x20000,0x200d8) (by decide)
      change 3040 ≤ (blockAt 3040#64 (BitVec.ofNat 64 i)).toNat ∧ (blockAt 3040#64 (BitVec.ofNat 64 i)).toNat < 3064 at b
      have h0 : a ≠ blockAt 3040#64 (BitVec.ofNat 64 i) := by rintro rfl;dsimp at b0;omega
      have h1 : a ≠ 0x20020#64 := by rintro rfl;exact (by decide : ¬((0x20020#64).toNat<0x20000 ∨ 0x200d8≤(0x20020#64).toNat)) b1
      simp only [m1,stepMem,if_neg h0,if_neg h1]
    have tail := ih m1 (i+1) (v>>>1) (by omega) inc
    change _ ∧ _ at tail ⊢
    have re : runMem (n+1) m0 (BitVec.ofNat 64 i) v =
        runMem n m1 (BitVec.ofNat 64 (i+1)) (v>>>1) := by rw [runMem,BitVec.ofNat_add]
    rw [re]
    exact ⟨by have := tail.1;omega,fun a h => (tail.2 a h).trans (fr a h)⟩

theorem verifyEmitter : Emitter false verCursor verifyEffect := by
  intro i n m s pos bound cursor_ok pc idx mask len
  have loaded : CodeAt (image false) 0x232c#64 loopCode := CodeAt.of_take (by decide) (by decide) (by decide) (by decide)
  obtain ⟨t,st,ret,advance,regs,mem⟩ := loop loaded n s i m pos bound cursor_ok pc idx mask len
  have result := run_frame n s.getMem i m bound cursor_ok
  refine ⟨_,t,le_rfl,st,ret,advance,regs,?_,?_,?_⟩
  · intro a h; rw [mem];exact result.2 a h
  · change (counter t.getMem).toNat ≤ i+n;rw [mem];exact result.1
  · refine ⟨m,?_,?_⟩ <;> simpa only [bits,List.length_ofFn] using (by first | rfl | exact mem)

#print axioms signEmitter
#print axioms verifyEmitter
end ShrincsGolfCandidate.Bgs4.Machine.WidthRoute
