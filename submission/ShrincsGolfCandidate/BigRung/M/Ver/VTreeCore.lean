import ShrincsGolfCandidate.BigRung.M.Ver.VTreeBlocks
import ShrincsGolfCandidate.BigRung.M.Ver.VLAYEROpk
import ShrincsGolfCandidate.BigRung.M.Dig.UNRANK

namespace ShrincsGolfCandidate.BigRung.M.Ver.VTREE

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Rv (Reaches Region CB read129 lo64 hi64)

abbrev D := BitVec.ofNat 64
abbrev byte := BitVec.ofNat 8

def watched : Reg → Bool
  | .x1 | .x2 | .x4 | .x8 | .x9 | .x14 | .x15 | .x16 | .x18 | .x19 | .x20 => true
  | _ => false

def visible (a : Word) : Prop := ¬ CB.contains a ∨ a = 176 ∨ a = 184

structure Delta (s t : MachineState) (rs : List (Reg × Word)) (ms : List (Word × Word)) : Prop where
  reg : ∀ r, watched r = true → t.getReg r = overlay s.getReg rs r
  mem : ∀ a, visible a → t.getMem a = overlay s.getMem ms a

theorem overlay_append {α : Type} [DecidableEq α] (f : α → Word) (xs ys : List (α × Word)) (a : α) :
    overlay f (xs ++ ys) a = overlay (overlay f ys) xs a := by
  induction xs with
  | nil => rfl
  | cons p xs ih => simp only [List.cons_append, overlay]; rw [ih]

theorem overlay_congr {α : Type} [DecidableEq α] {f g : α → Word} (xs : List (α × Word)) (a : α)
    (h : f a = g a) : overlay f xs a = overlay g xs a := by
  induction xs with
  | nil => exact h
  | cons p xs ih => simp only [overlay, ih]

theorem Delta.trans {s t u : MachineState} {r1 r2 m1 m2} (h : Delta s t r1 m1) (j : Delta t u r2 m2) :
    Delta s u (r2 ++ r1) (m2 ++ m1) := by
  constructor
  · intro r hr; rw [j.reg r hr, overlay_append]; exact overlay_congr _ _ (h.reg _ hr)
  · intro a ha; rw [j.mem a ha, overlay_append]; exact overlay_congr _ _ (h.mem _ ha)

theorem Delta.setPC (s : MachineState) (pc : Word) : Delta s (s.setPC pc) [] [] := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

def slot (tree u : ℕ) := 2064 + 288 * tree + 16 * u
def bitpos (tree u : ℕ) := 117 + 11 * tree + u
def value (s : MachineState) (tree u : ℕ) := VLAYER.valAt s (slot tree u) (bitpos tree u)

theorem high_visible (a : Word) (h : 192 ≤ a.toNat) : visible a := by
  left; simp only [Region.contains, CB]; omega

theorem byte_congr_high {s t : MachineState} {a : ℕ} (lo : 1280 ≤ a) (hi : a < 65536)
    (mem : ∀ x : Word, 1280 ≤ x.toNat → t.getMem x = s.getMem x) : t.getByte (D a) = s.getByte (D a) := by
  simp only [MachineState.getByte, Lib.align_eq, VLAYER.toNat_ofNat_lt (by omega : a < 2 ^ 64)]
  rw [mem _ (by rw [VLAYER.toNat_ofNat_lt (by omega)]; omega)]

theorem value_congr_high {s t : MachineState} {tree u : ℕ} (ht : tree < 4) (hu : u < 22)
    (mem : ∀ x : Word, 2048 ≤ x.toNat → t.getMem x = s.getMem x) : value t tree u = value s tree u :=
  VLAYER.valAt_congr _ _ _ _ (by unfold slot; omega) (by unfold slot; omega) (by unfold bitpos; omega) mem

theorem tagged {idx gc g tag : ℕ} (hi : idx < 2 ^ 39) (hc : gc < 512) (hg : g < 8) (ht : tag < 256) :
    (bor (D (Spec.wordAF 0 gc g idx)) (D tag)).toNat = Spec.wordAF tag gc g idx := by
  have hw : Spec.wordAF 0 gc g idx < 2 ^ 64 := by unfold Spec.wordAF; omega
  rw [VLAYER.or_tag _ _ ht (by rw [VLAYER.toNat_ofNat_lt hw]; unfold Spec.wordAF; omega), VLAYER.toNat_ofNat_lt hw]
  unfold Spec.wordAF; omega

structure Normal (s : MachineState) (v : BitVec 129) : Prop where
  value : read129 s 144 = v
  bit : s.getMem 160 &&& 1#64 = s.getMem 160
  zero : s.getMem 168 = 0

theorem Normal.copy {s t : MachineState} {v} (h : Normal s v)
    (mem : ∀ a : Word, 144 ≤ a.toNat → a.toNat ≤ 168 → t.getMem a = s.getMem a) : Normal t v := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← h.value]; unfold read129 Rv.read128
    rw [mem (144 + 16) (by decide) (by decide), mem (144 + 8) (by decide) (by decide), mem 144 (by decide) (by decide)]
  · rw [mem _ (by decide) (by decide)]; exact h.bit
  · rw [mem _ (by decide) (by decide)]; exact h.zero

structure Limbs (s : MachineState) (v : BitVec 129) : Prop where
  lo : s.getMem 144 = lo64 (Spec.lo v)
  hi : s.getMem 152 = hi64 (Spec.lo v)
  bit : s.getMem 160 = Lib.W (Spec.xbit v)

theorem load {image : Image} (B : Blocks image) (H : Hash) (s : MachineState) (tree u start stop : ℕ)
    (jump : Segment image (B.entry + D start) B.loadv.entry 1 1 yes [] (fun _ => [(.x31,B.entry+D stop)]) empty)
    (pc : s.pc = B.entry + D start) (ht : tree < 4) (hu : u < 22) (he : stop % 2 = 0)
    (cursor : s.getReg .x14 = D (slot tree u)) (bit : s.getReg .x15 = D (bitpos tree u)) :
    ∃ t, Reaches H image s t 16 16 [] ∧ t.pc = B.entry + D stop ∧ Normal t (value s tree u) ∧ Delta s t [] [] := by
  obtain ⟨j,st,jpc,jr,jm⟩ := jump s pc trivial
  have link : j.getReg .x31 = B.entry + D stop := jr _ (by decide)
  have cur : j.getReg .x14 = D (slot tree u) := (jr _ (by decide)).trans cursor
  have bn : Lib.LOADV.bit j = bitpos tree u := by
    rw [Lib.LOADV.bit, show j.getReg .x15 = D (bitpos tree u) from (jr _ (by decide)).trans bit,
      VLAYER.toNat_ofNat_lt (by unfold bitpos; omega)]
  have pre : Lib.LOADV.Pre j := by
    refine ⟨?_, by rw [bn]; unfold bitpos; omega, by rw [link]; exact B.even _ he⟩
    rw [cur]; constructor <;> rw [VLAYER.toNat_ofNat_lt (by unfold slot; omega)] <;> unfold slot <;> omega
  obtain ⟨t,run,tpc,post⟩ := (Lib.LOADV.contract B.loadv H) j jpc pre
  refine ⟨t, ((Reaches.of_steps st).trans run).of_eq rfl rfl rfl, tpc.trans link,
    ⟨?_, by rw [post.w2, BitVec.and_assoc, BitVec.and_self], post.w3⟩, ?_⟩
  · rw [post.value, bn, cur]
    have same : ∀ a, j.getMem a = s.getMem a := jm
    simp only [value, VLAYER.valAt, Spec.mk129, Rv.tailBit, Rv.tailDw, Rv.read128, same]
  · constructor
    · intro r hr; cases r <;> first | contradiction | exact (post.regs _ (by decide)).trans (jr _ (by decide))
    · intro a ha; apply (post.frame a ?_).trans (jm a)
      rcases ha with h | rfl | rfl
      · exact fun h' => h (Region.contains_of_subset (by decide) h')
      · decide
      · decide

theorem digit {image : Image} (H : Hash) (s : MachineState) {rd rs : Reg} {off : BitVec 12} {addr n : ℕ}
    (hf : fetch image s = some (.base (.LBU rd rs off))) (hr : rd = .x6 ∨ rd = .x13)
    (ha : s.getReg rs + signExtend12 off = D addr) (hv : addr < 65536) (hn : n < 256)
    (hb : s.getByte (D addr) = byte n) :
    ∃ t, Reaches H image s t 1 1 [] ∧ t.pc = s.pc + 4 ∧ t.getReg rd = D n ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have st := Lib.Steps.lbu hf (by rw [ha]; simp [accessValid, rangeValid, MEMORY_BYTES, VLAYER.toNat_ofNat_lt (by omega : addr < 2 ^ 64)]; omega)
  refine ⟨_, Reaches.of_steps st, rfl, ?_, ?_, ?_⟩
  · rcases hr with rfl | rfl <;> change (s.getByte _).zeroExtend 64 = _ <;> rw [ha, hb] <;>
      apply BitVec.eq_of_toNat_eq <;> simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat] <;> omega
  · rcases hr with rfl | rfl <;> intro r h <;> cases r <;> first | contradiction | rfl
  · rcases hr with rfl | rfl <;> exact fun _ => rfl

theorem walk {image : Image} (B : Blocks image) (H : Hash) (s : MachineState) (w0 : Word) (c p n : ℕ) (v : BitVec 129)
    (pc : s.pc = B.steps.entry) (link : (s.getReg .x30).toNat % 2 = 0) (hn : s.getReg .x13 = D n)
    (hc : c < 256) (hp : p + n < 256) (hw : s.getMem 128 = w0) (hcw : s.getMem 136 = Spec.CW (byte c) (byte p))
    (norm : Normal s v) (z6 : s.getMem 176 = 0) (z7 : s.getMem 184 = 0) :
    let act := Spec.walk w0.toNat c p v n
    ∃ t, Reaches H image s t (4 + 15*n) (4 + 144*n) (Spec.qtrace H act) ∧ t.pc = s.getReg .x30 ∧
      Limbs t (Spec.eval H act) ∧ Delta s t [] [] := by
  have cn : (byte c).toNat = c := Nat.mod_eq_of_lt hc
  have pn : (byte p).toNat = p := Nat.mod_eq_of_lt (by omega)
  have cnt : Lib.STEPS.count s = n := by rw [Lib.STEPS.count, hn, VLAYER.toNat_ofNat_lt (by omega)]
  have cb := cb_stepWords s w0 (byte c) (byte p) hw hcw norm.bit norm.zero z6 z7
  rw [norm.value] at cb
  obtain ⟨tr,res⟩ := steps_walk H w0 (byte c) n (byte p) v (by rw [pn]; omega)
  rw [cn,pn] at tr res
  obtain ⟨t,run,ret,post⟩ := Lib.STEPS.contract B.steps H s pc link
  have buf := post.cb
  rw [cnt,cb,res] at buf
  obtain ⟨_,low,high,bit,pad0,pad1⟩ := VLAYER.cb_index buf
  refine ⟨t,run.of_eq (by simp only [cnt]) (by simp only [cnt]) (by simp only [cnt,cb,tr]),ret,⟨low,high,bit⟩,?_,?_⟩
  · intro r hr; cases r <;> first | contradiction | exact post.regs _ (by decide)
  · intro a ha; rcases ha with h | rfl | rfl
    · exact post.frame a h
    · exact pad0.trans z6.symm
    · exact pad1.trans z7.symm

end ShrincsGolfCandidate.BigRung.M.Ver.VTREE

#print axioms ShrincsGolfCandidate.BigRung.M.Ver.VTREE.walk
