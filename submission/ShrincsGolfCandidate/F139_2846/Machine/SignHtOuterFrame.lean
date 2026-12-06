import ShrincsGolfCandidate.F139_2846.Machine.SignHtOuterHit
import ShrincsGolfCandidate.F139_2846.Machine.SignHtOuterAdvance

namespace ShrincsGolfCandidate.F139_2846.Machine.SignHtOuter

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Requests Digits DigitsCarry Simplex Spec
open Rv Base Images AutoLayout SignGlue
open SignStart (stack Inputs)
open SignDecodeHMsgEntry (digest)

set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

abbrev Covers (rs ws : List (Nat × Nat)) : Prop :=
  rs.all (fun r => ws.any (fun w => decide (w.1 ≤ r.1 ∧ r.2 ≤ w.2))) = true

theorem widen {rs ws : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside rs s t) (hc : Covers rs ws) : MemEqOutside ws s t := by
  apply h.mono
  intro p hp r hr
  obtain ⟨w, hw, hw'⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc _ hr)
  obtain ⟨h0, h1⟩ := of_decide_eq_true hw'
  exact (hp w hw).imp (fun h => h.trans_le h0) (fun h => h1.trans h)

abbrev outerRanges : List (Nat × Nat) :=
  [(0x24b0, 0x2cc0), (0x2d18, 0x2eb8), (0x2f20, 0x2f60), (0x2f70, 0x2f80)] ++ scratch

theorem layer_outer {s t : MachineState} {l : Fin 4} (h : MemEqOutside (layerRanges l) s t) :
    MemEqOutside outerRanges s t := widen h (by fin_cases l <;> decide)

theorem global_frame {s t : MachineState} {sk : SecretKey} {msg : Message} {a : Accepted} {b : BgsSig}
    (hf : MainFrame s sk msg) (hc : CachedAt s a) (hb : BgsSlots s b)
    (hp : s.getMem digest = word (digestOf a).pos.val)
    (hs : t.getReg .x2 = stack) (h8 : t.getReg .x8 = 0x1180#64)
    (hm : MemEqOutside outerRanges s t) :
    MainFrame t sk msg ∧ CachedAt t a ∧ BgsSlots t b ∧ t.getMem digest = word (digestOf a).pos.val := by
  refine ⟨⟨hs, h8, hf.inputs.of_frame hm (by decide) (by decide) (by decide),
    (hm _ (by decide)).trans hf.savedReturn⟩, ?_, ?_, (hm _ (by decide)).trans hp⟩
  · apply cache_of_words hc <;> intro p hlo hhi <;> apply hm <;> intro r hr <;>
      simp only [outerRanges, scratch, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hr <;> rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      omega
  · apply bgs_of_mem hb <;> intro p hlo hhi <;> apply hm <;> intro r hr <;>
      simp only [outerRanges, scratch, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hr <;> rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      omega

theorem factorials_of_frame {s t : MachineState} (h : FactorialsAt s)
    (hm : MemEqOutside outerRanges s t) : FactorialsAt t := by
  have he (p : Word) (hlo : 0x9000 ≤ p.toNat) (hhi : p.toNat < 0xd610) :
      ∀ r ∈ outerRanges, p.toNat < r.1 ∨ r.2 ≤ p.toNat := by
    intro r hr
    simp only [outerRanges, scratch, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hWord (base n k : Nat) (hn : n ≤ 526) (hb : base = 0x9000 ∨ base = 0xb200)
      (hk : k = 0 ∨ k = 8) :
      t.getMem (word (base + 16 * n) + word k) = s.getMem (word (base + 16 * n) + word k) := by
    apply hm
    have hp : (word (base + 16 * n) + word k).toNat = base + 16 * n + k := by
      rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
    exact he _ (by rw [hp]; omega) (by rw [hp]; omega)
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    rw [hWord 0x9000 n 8 hn (Or.inl rfl) (Or.inr rfl)]
    rw [show t.getMem (word (0x9000 + 16 * n)) = s.getMem (word (0x9000 + 16 * n)) by
      simpa only [show word 0 = 0#64 from rfl, BitVec.add_zero] using hWord 0x9000 n 0 hn (Or.inl rfl) (Or.inl rfl)]
    exact h.odd n hn
  · intro n hn
    rw [hWord 0xb200 n 8 hn (Or.inr rfl) (Or.inr rfl)]
    rw [show t.getMem (word (0xb200 + 16 * n)) = s.getMem (word (0xb200 + 16 * n)) by
      simpa only [show word 0 = 0#64 from rfl, BitVec.add_zero] using hWord 0xb200 n 0 hn (Or.inr rfl) (Or.inl rfl)]
    exact h.inv n hn
  · intro n hn
    rw [hm.getByte (by decide) _ (he _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
    exact h.val n hn

theorem rodata_of_frame {s t : MachineState} (h : RodataAt signImage s)
    (hm : MemEqOutside outerRanges s t) : RodataAt signImage t := by
  intro i hi
  rw [← h i hi, dataBase_sign]
  have hi' : i < 2264 := hi
  apply hm.getByte (by decide)
  have he : (word (0xfff720 + i)).toNat = 0xfff720 + i := bv_ofNat_toNat_of_lt (by omega)
  rw [he]
  intro r hr
  simp only [outerRanges, scratch, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem SeedAt.of_frame {s t : MachineState} {seed : Node} (h : SeedAt s seed)
    (hmem : MemEqOutside outerRanges s t) : SeedAt t seed :=
  ⟨(hmem _ (by decide)).trans h.low, (hmem _ (by decide)).trans h.high⟩

theorem counters_of_frame {s t : MachineState} {rs : List (Nat × Nat)}
    (hm : MemEqOutside rs s t)
    (h : ∀ i : Fin 4, ∀ r ∈ rs, (alignToDword (WireSlots.counterAddr i)).toNat < r.1 ∨
      r.2 ≤ (alignToDword (WireSlots.counterAddr i)).toNat) (i : Fin 4) :
    t.getWord32 (WireSlots.counterAddr i) = s.getWord32 (WireSlots.counterAddr i) := by
  simp only [MachineState.getWord32, hm _ (h i)]

theorem quotient_of_frame {s t : MachineState} {l : Fin 4} {q : Nat} {rs : List (Nat × Nat)}
    (h : QuotAt s (quotSlot l) q) (hm : MemEqOutside rs s t)
    (h₀ : ∀ r ∈ rs, (quotSlot l).toNat < r.1 ∨ r.2 ≤ (quotSlot l).toNat)
    (h₁ : ∀ r ∈ rs, (quotSlot l + 8#64).toNat < r.1 ∨ r.2 ≤ (quotSlot l + 8#64).toNat) :
    QuotAt t (quotSlot l) q := by
  simpa only [QuotAt, hm _ h₀, hm _ h₁] using h

theorem top_path (t : MachineState) (a : Accepted) (hc : CachedAt t a)
    (j : Fin (authCount 3)) :
    AuthNodeAt t (authSlot 3 j.val) (auth a.cache (digestOf a).pos.val
      ⟨j.val + 1, by have := j.isLt; change _ < 8; change j.val < 6 at this; omega⟩) := by
  have he : authSlot 3 j.val = word (0x2eb8 + 16 * j.val) := by
    change word (0x2cd8 + 16 * (30 + j.val)) = _
    congr 1
    omega
  rw [he]
  exact hc.path j

end ShrincsGolfCandidate.F139_2846.Machine.SignHtOuter
