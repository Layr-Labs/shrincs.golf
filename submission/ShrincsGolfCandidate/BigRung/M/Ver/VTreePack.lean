import ShrincsGolfCandidate.BigRung.M.Ver.VTreeCore

namespace ShrincsGolfCandidate.BigRung.M.Ver.VTREE

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Rv (lo64 hi64)

inductive Buffer | gb | fb deriving DecidableEq
def Buffer.base : Buffer → ℕ | .gb => 512 | .fb => 576
def Buffer.size : Buffer → ℕ | .gb => 3 | .fb => 7
def Buffer.blocks : Buffer → ℕ | .gb => 1 | .fb => 2
def Buffer.low (b : Buffer) (i : ℕ) := D (b.base + 8 + 16*i)
def Buffer.high (b : Buffer) (i : ℕ) := D (b.base + 16 + 16*i)
def Buffer.bitmap (b : Buffer) := b.low b.size
def Buffer.inside (b : Buffer) (a : Word) := b.base ≤ a.toNat ∧ a.toNat < b.base + 16*b.size+16

theorem Buffer.bounds (b : Buffer) : 512 ≤ b.base ∧ b.base ≤ 576 ∧ b.base % 8 = 0 ∧ b.size ≤ 7 := by cases b <;> decide

theorem bits_lt (xs : List (BitVec 129)) : Spec.bitsNat xs < 2 ^ xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih => simp only [Spec.bitsNat,List.length_cons,pow_succ]; have := x.isLt; omega

theorem bits_push (xs : List (BitVec 129)) (v : BitVec 129) :
    Spec.bitsNat (xs ++ [v]) = Spec.bitsNat xs + (Spec.xbit v).toNat * 2 ^ xs.length := by
  induction xs with
  | nil => simp [Spec.bitsNat, Spec.xbit_toNat]
  | cons x xs ih => simp only [List.cons_append,Spec.bitsNat,List.length_cons,ih,pow_succ]; ring

theorem push_or (xs : List (BitVec 129)) (v : BitVec 129) (hn : xs.length < 8) :
    bor (D (Spec.bitsNat xs)) (shl (Lib.W (Spec.xbit v)) (D xs.length)) = D (Spec.bitsNat (xs ++ [v])) := by
  have hb := bits_lt xs
  have hp : 2 ^ xs.length ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
  have hw : (Lib.W (Spec.xbit v)).toNat = (Spec.xbit v).toNat := by cases Spec.xbit v <;> rfl
  have hv : (Spec.xbit v).toNat * 2 ^ xs.length ≤ 2 ^ xs.length := by cases Spec.xbit v <;> simp
  apply BitVec.eq_of_toNat_eq
  change ((D (Spec.bitsNat xs)) ||| (Lib.W (Spec.xbit v) <<< ((D xs.length).toNat % 64))).toNat = _
  rw [VLAYER.toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega), VLAYER.or_shl _ _ _
    (by rw [VLAYER.toNat_ofNat_lt (by omega)]; exact hb) (by rw [hw]; omega), hw,
    VLAYER.toNat_ofNat_lt (by omega), bits_push, VLAYER.toNat_ofNat_lt (by omega)]

structure Packed (b : Buffer) (xs : List (BitVec 129)) (s : MachineState) : Prop where
  slots : ∀ i < xs.length, s.getMem (b.low i) = lo64 (Spec.lo (xs.getD i 0)) ∧
    s.getMem (b.high i) = hi64 (Spec.lo (xs.getD i 0))
  bitmap : s.getMem b.bitmap = D (Spec.bitsNat xs)

theorem Packed.empty {b : Buffer} {s : MachineState} (h : s.getMem b.bitmap = 0) : Packed b [] s := ⟨by simp, h⟩

theorem Buffer.layout (b : Buffer) (i : ℕ) (hi : i < b.size) :
    b.inside (b.low i) ∧ b.inside (b.high i) ∧ b.inside b.bitmap ∧
      (b.low i).toNat = b.base + 8 + 16*i ∧ (b.high i).toNat = b.base + 16 + 16*i := by
  obtain ⟨_,hb,_,hn⟩ := b.bounds
  simp only [Buffer.inside,Buffer.bitmap,Buffer.low,Buffer.high,VLAYER.toNat_ofNat_lt (by omega : b.base+8+16*i < 2^64),
    VLAYER.toNat_ofNat_lt (by omega : b.base+16+16*i < 2^64), VLAYER.toNat_ofNat_lt (by omega : b.base+8+16*b.size < 2^64)]
  exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,⟨by omega,by omega⟩,trivial,trivial⟩

theorem Buffer.vis {b : Buffer} {a : Word} (h : b.inside a) : visible a := high_visible a (by have := b.bounds; have := h.1; omega)

theorem Buffer.bm_inside (b : Buffer) : b.inside b.bitmap := by cases b <;> unfold Buffer.inside <;> decide

theorem Packed.copy {b : Buffer} {xs : List (BitVec 129)} {s t : MachineState} (h : Packed b xs s) (hn : xs.length ≤ b.size)
    (mem : ∀ a, b.inside a → t.getMem a = s.getMem a) : Packed b xs t := by
  constructor
  · intro i hi; have L := b.layout i (by omega); rw [mem _ L.1, mem _ L.2.1]; exact h.slots i hi
  · rw [mem _ b.bm_inside]; exact h.bitmap

def Buffer.writes (b : Buffer) (i : ℕ) (v : BitVec 129) (bitmap : Word) : List (Word × Word) :=
  [(b.bitmap, bitmap), (b.high i, hi64 (Spec.lo v)), (b.low i, lo64 (Spec.lo v))]

theorem store_form {s : MachineState} (b : Buffer) (r : Reg) (i : ℕ) (v : BitVec 129)
    (hi : i < b.size) (hr : s.getReg r = D i) (h : Limbs s v) :
    storeOk r (D b.base) b.bitmap s ∧ storeWords r (D b.base) b.bitmap s =
      b.writes i v (bor (s.getMem b.bitmap) (shl (Lib.W (Spec.xbit v)) (D i))) := by
  obtain ⟨lb,ub,al,ubn⟩ := b.bounds
  have low : packAddr s r (D b.base + 8) = b.low i := by
    rw [packAddr,hr,show shl (D i) 4 = D (16*i) from VLAYER.sll4 i (by omega)]; change D (16*i) + (D b.base + D 8) = _
    rw [← BitVec.ofNat_add,← BitVec.ofNat_add]; unfold Buffer.low; congr 1; omega
  have high : packAddr s r (D b.base + 16) = b.high i := by
    rw [packAddr,hr,show shl (D i) 4 = D (16*i) from VLAYER.sll4 i (by omega)]; change D (16*i) + (D b.base + D 16) = _
    rw [← BitVec.ofNat_add,← BitVec.ofNat_add]; unfold Buffer.high; congr 1; omega
  constructor
  · rw [storeOk,low,high]
    have L := b.layout i hi
    have hn : b.bitmap.toNat = b.base + 8 + 16*b.size := VLAYER.toNat_ofNat_lt (by omega)
    have ne {x y : Word} (hh : x.toNat ≠ y.toNat) : x ≠ y := fun eq => hh (congrArg BitVec.toNat eq)
    obtain ⟨_,_,_,ll,hh⟩ := L
    refine ⟨ne (by omega), ne (by omega), ne (by change 160 ≠ _; omega), ne (by change 160 ≠ _; omega), ?_, ?_⟩ <;>
      simp [accessValid, rangeValid, MEMORY_BYTES,ll,hh] <;> omega
  · rw [storeWords,low,high,hr,h.lo,h.hi,h.bit]; rfl

theorem Packed.push {b : Buffer} {xs : List (BitVec 129)} {s t : MachineState} {rs} (h : Packed b xs s)
    (v : BitVec 129) (hn : xs.length < b.size)
    (d : Delta s t rs (b.writes xs.length v (bor (s.getMem b.bitmap) (shl (Lib.W (Spec.xbit v)) (D xs.length))))) :
    Packed b (xs ++ [v]) t := by
  obtain ⟨_,ub,_,ubn⟩ := b.bounds
  have bm : b.bitmap.toNat = b.base+8+16*b.size := VLAYER.toNat_ofNat_lt (by omega)
  obtain ⟨ll,hh,_,ln,hn'⟩ := b.layout xs.length hn
  have ne {x y : Word} (hh : x.toNat ≠ y.toNat) : x ≠ y := fun eq => hh (congrArg BitVec.toNat eq)
  constructor
  · intro i hi; simp only [List.length_append,List.length_singleton] at hi
    obtain ⟨l,hg,_,lin,hin⟩ := b.layout i (by omega)
    rw [d.mem _ (Buffer.vis l), d.mem _ (Buffer.vis hg)]
    simp only [Buffer.writes,overlay,if_neg (ne (by omega) : b.low i ≠ b.bitmap),if_neg (ne (by omega) : b.high i ≠ b.bitmap),
      if_neg (ne (by omega) : b.low i ≠ b.high xs.length)]
    by_cases eq : i = xs.length
    · subst i; simp [List.getD_eq_getElem?_getD]
    · have lt : i < xs.length := by omega
      simp only [if_neg (ne (by omega) : b.low i ≠ b.low xs.length),if_neg (ne (by omega) : b.high i ≠ b.high xs.length),
        if_neg (ne (by omega) : b.high i ≠ b.low xs.length),List.getD_eq_getElem?_getD,List.getElem?_append_left lt]
      exact h.slots i lt
  · rw [d.mem _ (Buffer.vis b.bm_inside)]; change (if b.bitmap = b.bitmap then _ else _) = _
    rw [if_pos rfl,h.bitmap,push_or xs v (by omega)]

theorem pack_query (b : Buffer) (s : MachineState) (w : Word) (xs : List (BitVec 129)) (len : xs.length = b.size)
    (tag : s.getMem (D b.base) = w) (h : Packed b xs s) :
    queryOfWords (b.blocks-1) (s.readWords (D b.base) (8*b.blocks)) = Spec.packQuery w.toNat xs := by
  let vs : Fin b.size → BitVec 129 := fun i => xs.getD i 0
  have eq : List.ofFn vs = xs := by apply List.ext_getElem <;> simp [vs,len,List.getD_eq_getElem?_getD]
  have bm := h.bitmap
  rw [← eq,Spec.bitsNat_ofFn] at bm
  have leng : 8*b.blocks = (2*b.size + 1)+1 := by cases b <;> decide
  have ws : s.readWords (D b.base) (8*b.blocks) = w :: (Lib.loWords b.size vs ++ [D (Spec.xNat b.size vs)]) := by
    rw [leng,VLAYER.readWords_succ,tag,VLAYER.readWords_add]; congr 1
    have lows : s.readWords (D b.base + 8) (2*b.size) = Lib.loWords b.size vs := by
      apply VLAYER.readWords_lo; intro i
      have hh := h.slots i (by rw [len]; exact i.isLt)
      convert hh using 2 <;> congr 1 <;> change D b.base + D 8 + D _ = D _ <;>
        rw [← BitVec.ofNat_add,← BitVec.ofNat_add] <;> congr 1 <;> omega
    rw [lows]; congr 1
    change [s.getMem (D b.base + D 8 + D (8*(2*b.size)))] = _
    rw [show D b.base + D 8 + D (8*(2*b.size)) = b.bitmap by rw [← BitVec.ofNat_add,← BitVec.ofNat_add]; unfold Buffer.bitmap Buffer.low; congr 1; omega,bm]
  have ub := bits_lt xs
  have bs := b.bounds
  have powb : 2^xs.length ≤ 2^7 := Nat.pow_le_pow_right (by decide) (by omega)
  have pk := Lib.packed_words b.blocks b.size 0 w vs (by cases b <;> decide) (by cases b <;> decide)
    (by rw [← Spec.bitsNat_ofFn,eq]; omega)
  rw [ws]; apply pk.trans; rw [← eq, Spec.packQuery,Spec.packListNat_ofFn,List.length_ofFn]
  cases b <;> rfl

end ShrincsGolfCandidate.BigRung.M.Ver.VTREE

#print axioms ShrincsGolfCandidate.BigRung.M.Ver.VTREE.pack_query
