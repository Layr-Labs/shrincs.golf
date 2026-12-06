import ShrincsGolfCandidate.F139_2846.Machine.SignHtOuterTables

namespace ShrincsGolfCandidate.F139_2846.Machine.SignHtOuter

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Requests Digits DigitsCarry Simplex Spec Wire
open Rv Base Images AutoLayout SignGlue
open KeygenChainStep (SlotAt)
open SignBgsRunLayout (prefixSlot prefixOffset)

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

abbrev chainOffset (l : Fin 4) : Nat := (![50, 73, 95, 116] : Fin 4 → Nat) l
abbrev authOffset (l : Fin 4) : Nat := (![4, 13, 22, 30] : Fin 4 → Nat) l
abbrev chainSlot (l : Fin 4) (j : Nat) : Word := word (0x2000 + 24 * (chainOffset l + j))
abbrev authSlot (l : Fin 4) (j : Nat) : Word := word (0x2cd8 + 16 * (authOffset l + j))
abbrev quotSlot (l : Fin 4) : Word := word (0x2f20 + 16 * l.val)

def QuotAt (s : MachineState) (p : Word) (q : Nat) : Prop :=
  (s.getMem (p + 8#64)).toNat * 2 ^ 64 + (s.getMem p).toNat = q

theorem QuotAt.words {s : MachineState} {p : Word} {q : Nat} (h : QuotAt s p q) :
    s.getMem p = (BitVec.ofNat 128 q).extractLsb' 0 64 ∧
    s.getMem (p + 8#64) = (BitVec.ofNat 128 q).extractLsb' 64 64 := by
  have hlo := (s.getMem p).isLt
  have hhi := (s.getMem (p + 8#64)).isLt
  have hb : q < 2 ^ 128 := by unfold QuotAt at h; omega
  unfold QuotAt at h
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, pow_zero, Nat.div_one] <;> omega

structure LayerAt (s : MachineState) (l : Fin 4) (x : HtLayerSig l) : Prop where
  chains : ∀ j : Fin (htL l), SlotAt s (chainSlot l j.val) (x.wots j)
  auth : ∀ j : Fin (authCount l), AuthNodeAt s (authSlot l j.val) (x.auth j)
  quotient : QuotAt s (quotSlot l) x.authQuot.val
  counter : s.getWord32 (WireSlots.counterAddr l) = BitVec.ofNat 32 x.ctr

/-- Only the current signature fields and the machine work areas can change
    during a layer. Counter preservation is expressed per 32-bit lane. -/
abbrev scratch : List (Nat × Nat) :=
  [(0x1000, 0x1320), (0x4000, 0x8000), (0xffe000, 0xfff650)]

abbrev chainRange (l : Fin 4) : Nat × Nat :=
  (0x2000 + 24 * chainOffset l, 0x2000 + 24 * (chainOffset l + htL l))

abbrev authRange (l : Fin 4) : Nat × Nat :=
  (0x2cd8 + 16 * authOffset l, 0x2cd8 + 16 * (authOffset l + if l = 3 then 0 else authCount l))

abbrev quotientRange (l : Fin 4) : Nat × Nat := (0x2f20 + 16 * l.val, 0x2f30 + 16 * l.val)

abbrev layerRanges (l : Fin 4) : List (Nat × Nat) :=
  chainRange l :: authRange l :: quotientRange l :: (0x2f70, 0x2f80) :: scratch

structure LayerChange (l : Fin 4) (s t : MachineState) : Prop where
  mem : MemEqOutside (layerRanges l) s t
  counter : ∀ i : Fin 4, i ≠ l → t.getWord32 (WireSlots.counterAddr i) =
    s.getWord32 (WireSlots.counterAddr i)

theorem LayerAt.of_change {s t : MachineState} {l i : Fin 4} {x : HtLayerSig i}
    (h : LayerAt s i x) (hm : LayerChange l s t) (hn : i ≠ l) : LayerAt t i x := by
  have hc (j : Fin (htL i)) (off : Nat) (hoff : off ≤ 16) :
      t.getMem (chainSlot i j.val + word off) = s.getMem (chainSlot i j.val + word off) := by
    apply hm.mem
    have hj := j.isLt
    have ha : (chainSlot i j.val + word off).toNat = 0x2000 + 24 * (chainOffset i + j.val) + off :=
      (congrArg BitVec.toNat (bv_ofNat_add _ _)).trans (bv_ofNat_toNat_of_lt (by
        have h : chainOffset i + htL i ≤ 136 := by fin_cases i <;> decide
        omega))
    rw [ha]
    fin_cases i <;> fin_cases l <;>
      simp (config := {decide := true}) [chainRange, authRange, quotientRange, scratch, htL, authCount, htH] at hj hn ⊢ <;>
      omega
  have ha (j : Fin (authCount i)) (off : Nat) (hoff : off ≤ 8) :
      t.getMem (authSlot i j.val + word off) = s.getMem (authSlot i j.val + word off) := by
    apply hm.mem
    have hj := j.isLt
    have ha : (authSlot i j.val + word off).toNat = 0x2cd8 + 16 * (authOffset i + j.val) + off :=
      (congrArg BitVec.toNat (bv_ofNat_add _ _)).trans (bv_ofNat_toNat_of_lt (by
        have h : authOffset i + authCount i ≤ 36 := by fin_cases i <;> decide
        omega))
    rw [ha]
    fin_cases i <;> fin_cases l <;>
      simp (config := {decide := true}) [chainRange, authRange, quotientRange, scratch, htL, authCount, htH] at hj hn ⊢ <;>
      omega
  have hq₀ : t.getMem (quotSlot i) = s.getMem (quotSlot i) := by
    apply hm.mem
    fin_cases i <;> fin_cases l <;> first | contradiction | decide
  have hq₁ : t.getMem (quotSlot i + 8#64) = s.getMem (quotSlot i + 8#64) := by
    apply hm.mem
    fin_cases i <;> fin_cases l <;> first | contradiction | decide
  refine ⟨?_, ?_, ?_, (hm.counter _ hn).trans h.counter⟩
  · intro j
    obtain ⟨h0, h1, h2⟩ := h.chains j
    exact ⟨((show t.getMem (chainSlot i j.val) = s.getMem (chainSlot i j.val) by simpa only [show word 0 = 0#64 from rfl, BitVec.add_zero] using hc j 0 (by decide)).trans h0),
      (hc j 8 (by decide)).trans h1, (hc j 16 (by decide)).trans h2⟩
  · intro j
    obtain ⟨h0, h1⟩ := h.auth j
    exact ⟨((show t.getMem (authSlot i j.val) = s.getMem (authSlot i j.val) by simpa only [show word 0 = 0#64 from rfl, BitVec.add_zero] using ha j 0 (by decide)).trans h0),
      (ha j 8 (by decide)).trans h1⟩
  · simpa only [QuotAt, hq₀, hq₁] using h.quotient

private theorem slot_of_mem {s t : MachineState} {p : Word} {n : NodeC}
    (h : SlotAt s p n) (hm : ∀ d : Fin 3, t.getMem (p + word (8 * d.val)) =
      s.getMem (p + word (8 * d.val))) : SlotAt t p n := by
  obtain ⟨h0, h1, h2⟩ := h
  have hm0 : t.getMem p = s.getMem p := by simpa only [show word (8 * (0 : Fin 3).val) = 0#64 from rfl, BitVec.add_zero] using hm 0
  exact ⟨hm0.trans h0, (hm 1).trans h1, (hm 2).trans h2⟩

private theorem auth_of_mem {s t : MachineState} {p : Word} {n : NodeM}
    (h : AuthNodeAt s p n) (h0 : t.getMem p = s.getMem p)
    (h1 : t.getMem (p + 8#64) = s.getMem (p + 8#64)) : AuthNodeAt t p n :=
  ⟨h0.trans h.1, h1.trans h.2⟩

theorem bgs_of_mem {s t : MachineState} {b : BgsSig} (h : BgsSlots s b)
    (hc : ∀ p : Word, 0x2000 ≤ p.toNat → p.toNat < 0x24b0 → t.getMem p = s.getMem p)
    (hm : ∀ p : Word, 0x2cd8 ≤ p.toNat → p.toNat < 0x2d18 → t.getMem p = s.getMem p) :
    BgsSlots t b := by
  have hp (r : Fin 12) (j : Nat) (hj : prefixOffset r + j < 50) (d : Fin 3) :
      t.getMem (prefixSlot r j + word (8 * d.val)) = s.getMem (prefixSlot r j + word (8 * d.val)) := by
    have hd := d.isLt
    have haddr : (prefixSlot r j + word (8 * d.val)).toNat =
        0x2000 + 24 * (prefixOffset r + j) + 8 * d.val :=
      (congrArg BitVec.toNat (bv_ofNat_add _ _)).trans (bv_ofNat_toNat_of_lt (by omega))
    apply hc <;> rw [haddr] <;> omega
  have hp0 (r : Fin 12) (j : Nat) (hj : prefixOffset r + j < 50) {n : NodeC}
      (h0 : SlotAt s (prefixSlot r j) n) : SlotAt t (prefixSlot r j) n :=
    slot_of_mem h0 (hp r j hj)
  refine ⟨?_, ?_, hp0 5 0 (by decide) h.guard5, ?_, ?_, hp0 11 0 (by decide) h.guard11,
    ?_, slot_of_mem h.siblingC (fun d => hc _ (by fin_cases d <;> decide) (by fin_cases d <;> decide)), ?_⟩
  · intro j
    exact hp0 0 j.val (by have := j.isLt; change 0 + j.val < 50; omega) (h.first j)
  · intro r j
    exact hp0 _ _ (by fin_cases r <;> fin_cases j <;> decide) (h.high r j)
  · intro j
    exact hp0 _ _ (by fin_cases j <;> decide) (h.edge5 j)
  · intro r j
    exact hp0 _ _ (by fin_cases r <;> fin_cases j <;> decide) (h.low r j)
  · intro j
    exact hp0 _ _ (by fin_cases j <;> decide) (h.edge11 j)
  · intro j
    apply auth_of_mem (h.siblingsM j) <;> apply hm <;> fin_cases j <;> decide

theorem cache_of_words {s t : MachineState} {a : Accepted} (h : CachedAt s a)
    (hs : ∀ p : Word, 0x2cc0 ≤ p.toNat → p.toNat < 0x2cd8 → t.getMem p = s.getMem p)
    (ha : ∀ p : Word, 0x2eb8 ≤ p.toNat → p.toNat < 0x2f20 → t.getMem p = s.getMem p)
    (hq : ∀ p : Word, 0x2f60 ≤ p.toNat → p.toNat < 0x2f70 → t.getMem p = s.getMem p) :
    CachedAt t a := by
  refine ⟨⟨(hs _ (by decide) (by decide)).trans h.salt.1,
    (hs _ (by decide) (by decide)).trans h.salt.2.1, (hs _ (by decide) (by decide)).trans h.salt.2.2⟩, ?_, ?_⟩
  · simpa only [TopQuotAt, hq 0x2f60#64 (by decide) (by decide), hq 0x2f68#64 (by decide) (by decide)]
      using h.quotient
  · intro j
    apply auth_of_mem (h.path j) <;> apply ha <;> fin_cases j <;> decide

private theorem chain_case (t : MachineState) (a : Accepted) (b : BgsSig)
    (ls : SignHtSchedule.Layers) (hb : BgsSlots t b) (hl : ∀ l, LayerAt t l (ls l)) (i : Fin N_CHAIN) :
    SlotAt t (WireSlots.chainAddr i) (sigChainNode (assemble a b ls) i) := by
  have ha : WireSlots.chainAddr i = word (0x2000 + 24 * i.val) := bv_ofNat_add _ _
  rw [ha]
  unfold sigChainNode
  have hi : i.val < 136 := i.isLt
  by_cases hk0 : i.val < 4
  · rw [dif_pos hk0]
    have hh := hb.first ⟨i.val, hk0⟩
    change SlotAt t (word (0x2000 + 24 * (0 + i.val))) _ at hh
    rwa [Nat.zero_add] at hh
  rw [dif_neg hk0]
  by_cases hk1 : i.val < 20
  · rw [dif_pos hk1]
    let r : Fin 4 := ⟨(i.val - 4) / 4, by omega⟩
    let j : Fin 4 := ⟨(i.val - 4) % 4, by omega⟩
    have hh : ∀ r : Fin 4, prefixOffset ⟨r.val + 1, by have := r.isLt; omega⟩ = 4 + 4 * r.val := by intro r; fin_cases r <;> rfl
    have hOff := hh r
    have he : prefixSlot ⟨r.val + 1, by have := r.isLt; omega⟩ j.val = word (0x2000 + 24 * i.val) := by
      simp only [prefixSlot, hOff, r, j]
      congr 2
      omega
    exact he ▸ hb.high r j
  rw [dif_neg hk1]
  by_cases hk2 : i.val = 20
  · rw [dif_pos hk2]
    rw [hk2]
    exact hb.guard5
  rw [dif_neg hk2]
  by_cases hk3 : i.val < 25
  · rw [dif_pos hk3]
    let j : Fin 4 := ⟨i.val - 21, by omega⟩
    have he : prefixSlot 5 (j.val + 1) = word (0x2000 + 24 * i.val) := by
      change word (0x2000 + 24 * (20 + (i.val - 21 + 1))) = _
      congr 2
      omega
    exact he ▸ hb.edge5 j
  rw [dif_neg hk3]
  by_cases hk4 : i.val < 45
  · rw [dif_pos hk4]
    let r : Fin 5 := ⟨(i.val - 25) / 4, by omega⟩
    let j : Fin 4 := ⟨(i.val - 25) % 4, by omega⟩
    have hh : ∀ r : Fin 5, prefixOffset ⟨r.val + 6, by have := r.isLt; omega⟩ = 25 + 4 * r.val := by intro r; fin_cases r <;> rfl
    have hOff := hh r
    have he : prefixSlot ⟨r.val + 6, by have := r.isLt; omega⟩ j.val = word (0x2000 + 24 * i.val) := by
      simp only [prefixSlot, hOff, r, j]
      congr 2
      omega
    exact he ▸ hb.low r j
  rw [dif_neg hk4]
  by_cases hk5 : i.val = 45
  · rw [dif_pos hk5]
    rw [hk5]
    exact hb.guard11
  rw [dif_neg hk5]
  by_cases hk6 : i.val < 49
  · rw [dif_pos hk6]
    let j : Fin 3 := ⟨i.val - 46, by omega⟩
    have he : prefixSlot 11 (j.val + 1) = word (0x2000 + 24 * i.val) := by
      change word (0x2000 + 24 * (45 + (i.val - 46 + 1))) = _
      congr 2
      omega
    exact he ▸ hb.edge11 j
  rw [dif_neg hk6]
  by_cases hk7 : i.val = 49
  · rw [dif_pos hk7]
    rw [hk7]
    exact hb.siblingC
  rw [dif_neg hk7]
  by_cases hk8 : i.val < 73
  · rw [dif_pos hk8]
    let j : Fin (htL 0) := ⟨i.val - 50, by change i.val - 50 < 23; omega⟩
    have he : chainSlot 0 j.val = word (0x2000 + 24 * i.val) := by
      change word (0x2000 + 24 * (50 + (i.val - 50))) = _
      congr 2
      omega
    exact he ▸ (hl 0).chains j
  rw [dif_neg hk8]
  by_cases hk9 : i.val < 95
  · rw [dif_pos hk9]
    let j : Fin (htL 1) := ⟨i.val - 73, by change i.val - 73 < 22; omega⟩
    have he : chainSlot 1 j.val = word (0x2000 + 24 * i.val) := by
      change word (0x2000 + 24 * (73 + (i.val - 73))) = _
      congr 2
      omega
    exact he ▸ (hl 1).chains j
  rw [dif_neg hk9]
  by_cases hk10 : i.val < 116
  · rw [dif_pos hk10]
    let j : Fin (htL 2) := ⟨i.val - 95, by change i.val - 95 < 21; omega⟩
    have he : chainSlot 2 j.val = word (0x2000 + 24 * i.val) := by
      change word (0x2000 + 24 * (95 + (i.val - 95))) = _
      congr 2
      omega
    exact he ▸ (hl 2).chains j
  · rw [dif_neg hk10]
    let j : Fin (htL 3) := ⟨i.val - 116, by change i.val - 116 < 20; omega⟩
    have he : chainSlot 3 j.val = word (0x2000 + 24 * i.val) := by
      change word (0x2000 + 24 * (116 + (i.val - 116))) = _
      congr 2
      omega
    exact he ▸ (hl 3).chains j

private theorem merkle_case (t : MachineState) (a : Accepted) (b : BgsSig)
    (ls : SignHtSchedule.Layers) (hb : BgsSlots t b) (hl : ∀ l, LayerAt t l (ls l)) (i : Fin N_MERKLE) :
    AuthNodeAt t (WireSlots.merkleAddr i) (sigMerkleNode (assemble a b ls) i) := by
  rw [show WireSlots.merkleAddr i = word (0x2cd8 + 16 * i.val) from bv_ofNat_add _ _]
  unfold sigMerkleNode
  have hi : i.val < 36 := i.isLt
  split
  · rename_i h
    have he : WireSlots.merkleAddr ⟨i.val, by omega⟩ = word (0x2cd8 + 16 * i.val) := bv_ofNat_add _ _
    exact he ▸ hb.siblingsM ⟨i.val, h⟩
  split
  · let j : Fin (authCount 0) := ⟨i.val - 4, by change i.val - 4 < 9; omega⟩
    have he : authSlot 0 j.val = word (0x2cd8 + 16 * i.val) := by
      change word (0x2cd8 + 16 * (4 + (i.val - 4))) = _
      congr 2
      omega
    exact he ▸ (hl 0).auth j
  split
  · let j : Fin (authCount 1) := ⟨i.val - 13, by change i.val - 13 < 9; omega⟩
    have he : authSlot 1 j.val = word (0x2cd8 + 16 * i.val) := by
      change word (0x2cd8 + 16 * (13 + (i.val - 13))) = _
      congr 2
      omega
    exact he ▸ (hl 1).auth j
  split
  · let j : Fin (authCount 2) := ⟨i.val - 22, by change i.val - 22 < 8; omega⟩
    have he : authSlot 2 j.val = word (0x2cd8 + 16 * i.val) := by
      change word (0x2cd8 + 16 * (22 + (i.val - 22))) = _
      congr 2
      omega
    exact he ▸ (hl 2).auth j
  · let j : Fin (authCount 3) := ⟨i.val - 30, by change i.val - 30 < 6; omega⟩
    have he : authSlot 3 j.val = word (0x2cd8 + 16 * i.val) := by
      change word (0x2cd8 + 16 * (30 + (i.val - 30))) = _
      congr 2
      omega
    exact he ▸ (hl 3).auth j

theorem slots (t : MachineState) (a : Accepted) (b : BgsSig) (ls : SignHtSchedule.Layers)
    (hc : CachedAt t a) (hb : BgsSlots t b) (hl : ∀ l, LayerAt t l (ls l)) :
    WireSlots.At t (sigParts (assemble a b ls)) := by
  refine ⟨chain_case t a b ls hb hl, merkle_case t a b ls hb hl, hc.salt, ?_, fun l => (hl l).counter⟩
  intro i
  fin_cases i
  · exact (hl 0).quotient.words
  · exact (hl 1).quotient.words
  · exact (hl 2).quotient.words
  · exact (hl 3).quotient.words
  · exact QuotAt.words (p := 0x2f60#64) hc.quotient

end ShrincsGolfCandidate.F139_2846.Machine.SignHtOuter
