import ShrincsGolfCandidate.BigRung.M.Main.SignContracts
import ShrincsGolfCandidate.BigRung.M.Main.SignLayersBlocks

namespace ShrincsGolfCandidate.BigRung.M.Main.Layers

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (Reaches read128 lo64 hi64 tailBit tailField tailDw tailField_testBit)
open SignContracts

abbrev Part := ℕ × List (BitVec 129) × List (BitVec 128)

def Slots (i : Fin LAYERS) := InSlots (layerSlot0 i) ((layer i).chains + (layer i).height)
def AllSlots := InSlots 0 SLOTS
def Counter (i : Fin LAYERS) (b : ℕ) := layerCounterBit i ≤ b ∧ b < layerCounterBit i + (layer i).counterBits
def Extra (i : Fin LAYERS) (b : ℕ) := Image.layerExtraBit i ≤ b ∧ b < Image.layerExtraBit i + (layer i).chains
def Bits (i : Fin LAYERS) (b : ℕ) := Counter i b ∨ Extra i b
def Since {α : Type} (f : Fin LAYERS → α → Prop) (n : ℕ) (a : α) := ∃ i : Fin LAYERS, n ≤ i.val ∧ f i a

theorem layout (i : Fin LAYERS) : 73 ≤ layerSlot0 i ∧ layerSlot0 i + (layer i).chains + (layer i).height ≤ 205 ∧
    Image.layerExtraBit i + (layer i).chains ≤ 254 ∧ 161 ≤ Image.layerExtraBit i ∧
    layerCounterBit i + (layer i).counterBits ≤ 117 ∧ (layer i).counterBits = 23 ∧ (layer i).chains ≤ 24 := by
  revert i; decide

theorem ordered (i j : Fin LAYERS) (h : i < j) : layerSlot0 i + (layer i).chains + (layer i).height ≤ layerSlot0 j ∧
    Image.layerExtraBit i + (layer i).chains ≤ Image.layerExtraBit j ∧
    layerCounterBit i + (layer i).counterBits ≤ layerCounterBit j := by revert i j; decide

theorem allSlots_iff (a : Word) : AllSlots a ↔ 2048 ≤ a.toNat ∧ a.toNat < 5328 := by
  change (2048 + 16 * 0 ≤ _ ∧ _ < 2048 + 16 * (0 + SLOTS)) ↔ _
  rw [show SLOTS = 205 by decide]

theorem slots_all {i : Fin LAYERS} {a : Word} (h : Slots i a) : AllSlots a := by
  rw [allSlots_iff]; obtain ⟨hl, hh, _⟩ := layout i; unfold Slots InSlots at h; omega

theorem slots_disjoint {i j : Fin LAYERS} (h : i < j) {a : Word} (hi : Slots i a) (hj : Slots j a) : False := by
  have := (ordered i j h).1; unfold Slots InSlots at hi hj; omega

theorem bits_lt {i : Fin LAYERS} {b : ℕ} (h : Bits i b) : b < 256 := by
  obtain ⟨_, _, ha, _, hb, _⟩ := layout i; rcases h with h | h <;> obtain ⟨_, _⟩ := h <;> omega

theorem bits_disjoint {i j : Fin LAYERS} (h : i < j) {b : ℕ} (hi : Bits i b) (hj : Bits j b) : False := by
  obtain ⟨_, h1, h2⟩ := ordered i j h
  obtain ⟨_, _, _, h3, h4, _⟩ := layout i
  obtain ⟨_, _, _, h5, h6, _⟩ := layout j
  rcases hi with hi | hi <;> rcases hj with hj | hj <;> obtain ⟨_, _⟩ := hi <;> obtain ⟨_, _⟩ := hj <;> omega

def CoreAddr (a : Word) : Prop := let n := a.toNat
  (32 ≤ n ∧ n < 64) ∨ (176 ≤ n ∧ n < 192) ∨ (232 ≤ n ∧ n < 256) ∨ (352 ≤ n ∧ n < 384) ∨
  (1232 ≤ n ∧ n < 1288) ∨ (16776576 ≤ n ∧ n < 16777216)

structure Fixed (sk : SecretKey) (idx : ℕ) (s : MachineState) : Prop where
  idxBound : idx < 2 ^ HYPERTREE_BITS
  idxMem : s.getMem 0x500 = BitVec.ofNat 64 idx
  loaded : Image.Loaded s
  key : ∀ j : Fin 4, s.getMem (BitVec.ofNat 64 (32 + 8*j.val)) = sk.extractLsb' (64*j.val) 64
  cb : ∀ j < 2, s.getMem (BitVec.ofNat 64 (176 + 8*j)) = 0
  nb : ∀ j < 3, s.getMem (BitVec.ofNat 64 (232 + 8*j)) = 0
  db : ∀ j < 4, s.getMem (BitVec.ofNat 64 (352 + 8*j)) = 0
  pb : ∀ j < 6, s.getMem (BitVec.ofNat 64 (1232 + 8*j)) = 0

theorem Fixed.transfer {sk idx s t} (h : Fixed sk idx s) (hm : ∀ a, CoreAddr a → t.getMem a = s.getMem a) :
    Fixed sk idx t := by
  refine ⟨h.idxBound, (hm _ (by unfold CoreAddr; decide)).trans h.idxMem, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intros j
  any_goals intro hj
  all_goals rw [hm]; first | exact h.loaded j hj | exact h.key j | exact h.cb j hj | exact h.nb j hj | exact h.db j hj | exact h.pb j hj
  all_goals simp only [CoreAddr, BitVec.toNat_ofNat, show Rv.DATA.base = 16776576 from rfl]; omega

structure Fresh (n : ℕ) (s : MachineState) : Prop where
  slot : ∀ i : Fin LAYERS, n ≤ i.val → ∀ a, Slots i a → s.getMem a = 0
  bit : ∀ i : Fin LAYERS, n ≤ i.val → ∀ b, Bits i b → tailBit s b = false

structure SigFrame (ms : Word → Prop) (bs : ℕ → Prop) (s t : MachineState) : Prop where
  slot : ∀ a, AllSlots a → ¬ ms a → t.getMem a = s.getMem a
  bit : ∀ b < 256, ¬ bs b → tailBit t b = tailBit s b

abbrev LayerFrame (i : Fin LAYERS) := SigFrame (Slots i) (Bits i)
abbrev RestFrame (n : ℕ) := SigFrame (Since Slots n) (Since Bits n)

theorem Fresh.next {i : Fin LAYERS} {s t} (hz : Fresh i.val s) (hf : LayerFrame i s t) : Fresh (i.val+1) t := by
  constructor
  · intro j hj a ha
    rw [hf.slot a (slots_all ha) (fun h => slots_disjoint (show i < j from hj) h ha)]; exact hz.slot j (by omega) a ha
  · intro j hj b hb
    rw [hf.bit b (bits_lt hb) (fun h => bits_disjoint (show i < j from hj) h hb)]; exact hz.bit j (by omega) b hb

theorem frame_cons {i : Fin LAYERS} {s t u} (ha : LayerFrame i s t) (hb : RestFrame (i.val+1) t u) :
    RestFrame i.val s u := by
  constructor
  · intro a hAll hn
    exact (hb.slot a hAll (fun ⟨j,hj,h⟩ => hn ⟨j,by omega,h⟩)).trans (ha.slot a hAll (fun h => hn ⟨i,le_rfl,h⟩))
  · intro b hAll hn
    exact (hb.bit b hAll (fun ⟨j,hj,h⟩ => hn ⟨j,by omega,h⟩)).trans (ha.bit b hAll (fun h => hn ⟨i,le_rfl,h⟩))

structure Inv (base : Word) (sk : SecretKey) (idx n : ℕ) (msg : BitVec 128) (s : MachineState) : Prop where
  pc : s.pc = base + (if n = LAYERS then 488 else 304)
  index : s.getReg .x8 = BitVec.ofNat 64 n
  sp : s.getReg .x2 = BitVec.ofNat 64 Rv.DATA.base
  msgLo : s.getMem 0x150 = lo64 msg
  msgHi : s.getMem 0x158 = hi64 msg
  fixed : Fixed sk idx s
  fresh : Fresh n s

structure Packed (i : Fin LAYERS) (p : Part) (s : MachineState) : Prop where
  counter : tailField s (layerCounterBit i) (layer i).counterBits = p.1
  value : ∀ c < (layer i).chains, Recorded s (layerSlot0 i + c) (Image.layerExtraBit i + c) (p.2.1.getD c 0)
  path : ∀ e < (layer i).height, sigSlot s (layerSlot0 i + (layer i).chains + e) = p.2.2.getD e 0

theorem field_congr {i : Fin LAYERS} {s t : MachineState}
    (h : ∀ b, Counter i b → tailBit t b = tailBit s b) :
    tailField t (layerCounterBit i) (layer i).counterBits = tailField s (layerCounterBit i) (layer i).counterBits := by
  have hw := (layout i).2.2.2.2.2.1
  apply Nat.eq_of_testBit_eq; intro b
  rw [tailField_testBit _ _ _ _ (by omega), tailField_testBit _ _ _ _ (by omega)]
  by_cases hb : b < (layer i).counterBits
  · rw [h _ ⟨by omega, by omega⟩]
  · simp [hb]

theorem slot_congr {i : Fin LAYERS} {s t : MachineState} {j : ℕ} (hl : layerSlot0 i ≤ j)
    (hh : j < layerSlot0 i + (layer i).chains + (layer i).height)
    (h : ∀ a, Slots i a → t.getMem a = s.getMem a) : sigSlot t j = sigSlot s j := by
  obtain ⟨_, hb, _⟩ := layout i
  unfold sigSlot read128; rw [h, h]
  all_goals simp only [Slots, InSlots, BitVec.toNat_add, BitVec.toNat_ofNat, show (8 : Word).toNat = 8 from rfl]; omega

theorem Packed.after {i : Fin LAYERS} {p s t} (hp : Packed i p s) (hf : RestFrame (i.val+1) s t) : Packed i p t := by
  have ms := fun a (ha : Slots i a) => hf.slot a (slots_all ha) (fun ⟨j,hj,h⟩ => slots_disjoint (show i < j from hj) ha h)
  have bs := fun b (hb : Bits i b) => hf.bit b (bits_lt hb) (fun ⟨j,hj,h⟩ => bits_disjoint (show i < j from hj) hb h)
  constructor
  · exact (field_congr (fun b h => bs b (Or.inl h))).trans hp.counter
  · intro c hc
    exact ⟨(slot_congr (by omega) (by omega) ms).trans (hp.value c hc).1,
      (bs _ (Or.inr ⟨by omega, by omega⟩)).trans (hp.value c hc).2⟩
  · intro e he; exact (slot_congr (by omega) (by omega) ms).trans (hp.path e he)

end ShrincsGolfCandidate.BigRung.M.Main.Layers
