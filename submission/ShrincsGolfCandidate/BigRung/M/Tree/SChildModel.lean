import ShrincsGolfCandidate.BigRung.M.Tree.SChildInputs
import ShrincsGolfCandidate.BigRung.M.Tree.SChildPack
import ShrincsGolfCandidate.BigRung.M.Dig.UNRANK
import ShrincsGolfCandidate.BigRung.Spec.Bridge

namespace ShrincsGolfCandidate.BigRung.M.Tree.SCHILD

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.M.Lib
open ShrincsGolfCandidate.BigRung.M.Dig.UNRANK (cw revByte wordByte)
open ShrincsGolfCandidate.BigRung.Rv (CB NB GB FB SIG RegsPreserved)

structure Params where
  sk : SecretKey
  gc : Fin 512
  idx : Fin (2^39)
  rank : Fin CODEWORDS
  yes : Bool
  slot : ℕ
  bit : ℕ
  slotsOk : ∀ i ≤ 28, SlotAddr (word (slot+16*i))
  bitsOk : bit+28 < 256

def Params.which (p : Params) : Option (List GroupW) := if p.yes then some (frozen.unrankCodeword p.rank) else none
def Params.gw (p : Params) (g : ℕ) := p.which.map fun ws => ws.getD g default
def Params.cd (p : Params) (g c : ℕ) := (GroupW.revealedDist (p.gw g)).map fun ds => ds.getD c 0
def Params.gd (p : Params) (g : ℕ) := GroupW.hiddenDist (p.gw g)
def Params.rev (p : Params) (g : ℕ) := (GroupW.revealedDist (p.gw g)).isSome
def Params.hid (p : Params) (g : ℕ) := (p.gd g).isSome
def Params.af (p : Params) (tag g : ℕ) := wordAF tag p.gc g p.idx
def Params.chain (p : Params) (g c : ℕ) := Spec.chain (p.af 6 g) (p.af 7 g) c p.sk 32 (p.cd g c)
def Params.group (p : Params) (g : ℕ) := Spec.group frozen.child p.sk p.idx p.gc g (p.gw g)
def Params.child (p : Params) := childKey frozen.child p.sk p.idx p.gc p.which
def Params.slotAt (p : Params) (i : ℕ) := p.slot + 16*i
def Params.bitAt (p : Params) (i : ℕ) := p.bit + i

theorem Params.tag (p : Params) {tag g : ℕ} (ht : tag < 256) (hg : g < 8) :
    word (p.af 0 g) ||| word tag = word (p.af tag g) := af_tag ht p.gc.isLt hg p.idx.isLt
theorem Params.fits (p : Params) {tag g : ℕ} (ht : tag < 256) (hg : g < 8) :
    p.af tag g < 2^64 := af_lt ht p.gc.isLt hg p.idx.isLt

theorem cd_flag (p : Params) (g c : ℕ) : (p.cd g c).isSome = p.rev g := by simp [Params.cd,Params.rev]

theorem getD_fn {α : Type} {n i : ℕ} (f : Fin n → α) (d : α) (h : i < n) :
    (List.ofFn f).getD i d = f ⟨i,h⟩ := by rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_ofFn]

theorem group_at (p : Params) (g : Fin child.k) : p.gw g =
    (if p.yes then some (groupWOf ((cw p.rank).1 g)) else none) := by
  simp only [Params.gw,Params.which,unrankCodeword_bridge _ p.rank.isLt, M.Dig.UNRANK.cw, Nat.mod_eq_of_lt p.rank.isLt]
  cases p.yes <;> simp [getD_fn _ _ g.isLt]

structure Source (p : Params) (s : MachineState) : Prop where
  sk : skOf s = p.sk
  revBytes : ∀ g : Fin child.k, s.getByte (word (1384+g)) = BitVec.ofNat 8 (revByte p.rank g)
  digits : ∀ g : Fin child.k, ∀ k < 4, s.getByte (word (1392+4*g+k)) = BitVec.ofNat 8 (wordByte p.rank g k)
  pad : s.getMem 176 = 0 ∧ s.getMem 184 = 0

theorem Source.control {p : Params} {s : MachineState} (src : Source p s) (g : Fin child.k) :
    ((s.getByte (word (1384+g))).setWidth 64 &&& word p.yes.toNat) = word (p.rev g).toNat ∧
      (((s.getByte (word (1384+g))).setWidth 64 ^^^ 1) &&& word p.yes.toNat) = word (p.hid g).toNat := by
  rw [src.revBytes]; unfold Params.rev Params.hid Params.gd; rw [group_at]
  cases hg : ((cw p.rank).1 g) <;> cases p.yes <;> simp [M.Dig.UNRANK.revByte,hg,groupWOf,GroupW.revealedDist,GroupW.hiddenDist]

theorem Source.distances {p : Params} {s : MachineState} (src : Source p s) (g : Fin child.k) (c : Fin 3) :
    (p.cd g c).getD 0 ≤ 31 ∧ (p.gd g).getD 0 ≤ 15 ∧
      (if p.rev g then (s.getByte (word (1392+4*g+c))).setWidth 64 else 0) = word ((p.cd g c).getD 0) ∧
      (if p.hid g then (s.getByte (word (1392+4*g+3))).setWidth 64 else 0) = word ((p.gd g).getD 0) := by
  rw [src.digits g c (by have := c.isLt; omega), src.digits g 3 (by decide)]
  unfold Params.cd Params.gd Params.rev Params.hid Params.gd; rw [group_at]
  cases h : ((cw p.rank).1 g) with
  | inl a =>
    have bound : (a.1 c).val < 32 := (a.1 c).isLt
    have size : child.w = 32 := rfl
    cases p.yes <;> simp [M.Dig.UNRANK.wordByte,h,groupWOf, GroupW.revealedDist,GroupW.hiddenDist,
      c.isLt,show c.val < child.s from c.isLt] <;> constructor
    · omega
    · apply BitVec.setWidth_ofNat_of_le_of_lt (by decide); omega
  | inr b =>
    have bound : b.val < 16 := b.isLt
    cases p.yes <;> simp [M.Dig.UNRANK.wordByte,h,groupWOf,GroupW.revealedDist,GroupW.hiddenDist,
      BitVec.setWidth_ofNat_of_le_of_lt (by decide : 8 ≤ 64) (by omega : b.val < 2^8)] <;> omega

def writes (a : Word) (slot bit : ℕ) (old : Word) : List Value → Word
  | [] => old
  | v :: vs => writes a (slot+16) (bit+1) (savedWord slot bit v a old) vs

theorem writes_append (a : Word) (xs ys : List Value) (slot bit : ℕ) (old : Word) :
    writes a slot bit old (xs ++ ys) = writes a (slot+16*xs.length) (bit+xs.length) (writes a slot bit old xs) ys := by
  induction xs generalizing slot bit old with
  | nil => simp [writes]
  | cons v vs ih => simp only [List.cons_append,writes,List.length_cons,ih]; congr 1 <;> omega

theorem writes_below (p : Params) (a : Word) (ha : a.toNat < 2048) (vs : List Value) (i : ℕ)
    (hlen : i+vs.length ≤ 28) (old : Word) : writes a (p.slotAt i) (p.bitAt i) old vs = old := by
  induction vs generalizing i old with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.length_cons] at hlen
    rw [writes,saved_below (slot := p.slotAt i) (bit := p.bitAt i) (p.slotsOk i (by omega)) (by have := p.bitsOk; unfold Params.bitAt; omega) ha,
      show p.slotAt i + 16 = p.slotAt (i+1) by unfold Params.slotAt; omega,
      show p.bitAt i + 1 = p.bitAt (i+1) by unfold Params.bitAt; omega]; exact ih _ (by omega) _

def CZone (a : Word) : Prop := CB.contains a ∨ GB.contains a
def GZone (a : Word) : Prop := CZone a ∨ FB.contains a
def Zone (a : Word) : Prop := GZone a ∨ (NB.sub 8 32).contains a
def Effect (zone : Word → Prop) (p : Params) (i : ℕ) (vs : List Value) (s t : MachineState) : Prop :=
  ∀ a, ¬ zone a → t.getMem a = writes a (p.slotAt i) (p.bitAt i) (s.getMem a) vs

theorem Effect.join {z : Word → Prop} {p : Params} {i : ℕ} {xs ys : List Value} {s t u : MachineState}
    (h : Effect z p i xs s t) (k : Effect z p (i+xs.length) ys t u) : Effect z p i (xs++ys) s u := by
  intro a ha; rw [k a ha,h a ha,writes_append]; congr 1 <;> simp only [Params.slotAt,Params.bitAt] <;> omega

theorem Source.move {p : Params} {s t : MachineState} (src : Source p s) (pad : t.getMem 176 = 0 ∧ t.getMem 184 = 0)
    (mem : ∀ a : Word, (a.toNat < 128 ∨ 704 ≤ a.toNat) → a.toNat < 2048 → t.getMem a = s.getMem a) : Source p t := by
  have bytes : ∀ n : ℕ, 1384 ≤ n → n < 1424 → t.getByte (word n) = s.getByte (word n) := by
    intro n lo hi; unfold MachineState.getByte; rw [mem _ (by right; rw [align_eq]; simp [BitVec.toNat_ofNat]; omega)
      (by rw [align_eq]; simp [BitVec.toNat_ofNat]; omega)]
  refine ⟨?_, fun g => (bytes _ (by omega) (by have : g.val < 7 := g.isLt; omega)).trans (src.revBytes g),
    fun g k hk => (bytes _ (by omega) (by have : g.val < 7 := g.isLt; omega)).trans (src.digits g k hk),pad⟩
  rw [← src.sk]; unfold skOf; rw [mem _ (Or.inl (by decide)) (by decide), mem _ (Or.inl (by decide)) (by decide),
    mem _ (Or.inl (by decide)) (by decide),mem _ (Or.inl (by decide)) (by decide)]

theorem Source.ofEffect {p : Params} {s t : MachineState} (src : Source p s) {i : ℕ} {vs : List Value}
    (bound : i+vs.length ≤ 28) (h : Effect GZone p i vs s t) (pad : t.getMem 176 = 0 ∧ t.getMem 184 = 0) : Source p t := by
  apply src.move pad; intro a ha hb
  exact (h a (by unfold GZone CZone; change ¬ (((128 ≤ _ ∧ _ < 192) ∨ (512 ≤ _ ∧ _ < 576)) ∨ (576 ≤ _ ∧ _ < 704)); omega)).trans
    (writes_below p a hb vs i bound _)

end ShrincsGolfCandidate.BigRung.M.Tree.SCHILD

#print axioms ShrincsGolfCandidate.BigRung.M.Tree.SCHILD.Source.distances
