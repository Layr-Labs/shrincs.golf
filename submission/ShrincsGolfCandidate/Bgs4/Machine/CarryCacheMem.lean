import ShrincsGolfCandidate.Bgs4.Machine.CarryCacheLayout

namespace ShrincsGolfCandidate.Bgs4.Machine.CarryCache
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4 Scheme Wire TopCache
open Machine.Rv Machine.Base Machine.BuildTree
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

def ValidKey (k : Nat × Nat) : Prop := k.1 ≤ 9 ∧ k.2 < 2 ^ (9 - k.1)
def index (k : Nat × Nat) : Nat := heapIndex 9 k.1 k.2

theorem index_bound (k : Nat × Nat) (hk : ValidKey k) : 1 ≤ index k ∧ index k < 1024 := by
  rcases k with ⟨level, i⟩
  obtain ⟨hl, hi⟩ := hk
  dsimp only at hl hi
  interval_cases level <;> norm_num [index, heapIndex] at * <;> omega

theorem index_inj (k j : Nat × Nat) (hk : ValidKey k) (hj : ValidKey j) : index k = index j → k = j := by
  rcases k with ⟨kl, ki⟩
  rcases j with ⟨jl, ji⟩
  obtain ⟨hk, hi⟩ := hk
  obtain ⟨hj, hjj⟩ := hj
  dsimp only at hk hi hj hjj
  intro h
  have hlev : kl = jl := by
    by_cases hlt : 9 - kl < 9 - jl
    · have hp := Nat.pow_le_pow_right (n := 2) (by decide) (show 9 - kl + 1 ≤ 9 - jl by omega)
      rw [pow_succ] at hp
      unfold index heapIndex at h
      dsimp only at h
      omega
    · by_cases hgt : 9 - jl < 9 - kl
      · have hp := Nat.pow_le_pow_right (n := 2) (by decide) (show 9 - jl + 1 ≤ 9 - kl by omega)
        rw [pow_succ] at hp
        unfold index heapIndex at h
        dsimp only at h
        omega
      · omega
  subst jl
  unfold index heapIndex at h
  dsimp only at h
  have : ki = ji := by omega
  subst ji
  rfl

def addr (i off : Nat) : Word := BitVec.ofNat 64 (0x200000 + 16 * i + off)

theorem addr_nat {i off : Nat} (hi : i < 1024) (ho : off < 16) :
    (addr i off).toNat = 0x200000 + 16 * i + off := by
  unfold addr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem addr_inj {i j a b : Nat} (hi : i < 1024) (hj : j < 1024) (ha : a < 16) (hb : b < 16) :
    addr i a = addr j b ↔ i = j ∧ a = b := by
  constructor
  · intro h
    have hnat := congrArg BitVec.toNat h
    rw [addr_nat hi ha, addr_nat hj hb] at hnat
    omega
  · rintro ⟨rfl, rfl⟩; rfl

def NodeAt (s : MachineState) (i : Nat) (nd : Node) : Prop :=
  nodeHi nd = false ∧ s.getMem (addr i 0) = nodeLo0 nd ∧ s.getMem (addr i 8) = nodeLo1 nd ∧ InMerkle nd

def CacheAt (s : MachineState) (cache : Table) : Prop := ∀ k, ValidKey k → NodeAt s (index k) (cache k)

def readCache (s : MachineState) : Table := fun k =>
  mkNodeWords (s.getMem (addr (index k) 0)) (s.getMem (addr (index k) 8)) false

theorem cacheAt_read (s : MachineState)
    (hm : ∀ k, ValidKey k → InMerkle (readCache s k)) : CacheAt s (readCache s) := by
  intro k hk
  exact ⟨nodeHi_mkNodeWords _ _ _, (nodeLo0_mkNodeWords _ _ _).symm, (nodeLo1_mkNodeWords _ _ _).symm, hm k hk⟩

theorem merkle_hi (a : BitVec 256) : nodeHi (merkleNodeOf a) = false := by
  have hb := inMerkle_merkleNodeOf a
  unfold InMerkle MERKLE_RADIX at hb
  have hlt : (merkleNodeOf a).toNat < 2 ^ 128 := lt_trans hb (by norm_num)
  unfold nodeHi
  rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]
  rfl

theorem CacheAt.of_mem {s t : MachineState} {cache : Table} (hc : CacheAt s cache)
    (hm : ∀ i off, 1 ≤ i → i < 1024 → (off = 0 ∨ off = 8) → t.getMem (addr i off) = s.getMem (addr i off)) :
    CacheAt t cache := by
  intro k hk
  have hi := index_bound k hk
  obtain ⟨hh, h0, h8, hM⟩ := hc k hk
  exact ⟨hh, (hm _ _ hi.1 hi.2 (Or.inl rfl)).trans h0, (hm _ _ hi.1 hi.2 (Or.inr rfl)).trans h8, hM⟩

theorem CacheAt.store {s t : MachineState} {cache : Table} (hc : CacheAt s cache)
    (key : Nat × Nat) (hk : ValidKey key) (nd : Node) (hnd : nodeHi nd = false) (hM : InMerkle nd)
    (hm : ∀ a, t.getMem a = if a = addr (index key) 8 then nodeLo1 nd else
      if a = addr (index key) 0 then nodeLo0 nd else s.getMem a) :
    CacheAt t (Function.update cache key nd) := by
  intro k hvalid
  have hi := (index_bound k hvalid).2
  have hj := (index_bound key hk).2
  by_cases he : k = key
  · subst k
    rw [Function.update_self]
    refine ⟨hnd, ?_, ?_, hM⟩
    · rw [hm, if_neg (by intro h; have := (addr_inj hi hj (by decide) (by decide)).mp h; omega), if_pos rfl]
    · rw [hm, if_pos rfl]
  · rw [Function.update_of_ne he]
    have hn : index k ≠ index key := fun h => he (index_inj k key hvalid hk h)
    have hne : ∀ a b, a < 16 → b < 16 → addr (index k) a ≠ addr (index key) b :=
      fun a b ha hb hh => hn ((addr_inj hi hj ha hb).mp hh).1
    obtain ⟨hh, h0, h8, hM⟩ := hc k hvalid
    refine ⟨hh, ?_, ?_, hM⟩
    · rw [hm, if_neg (hne 0 8 (by decide) (by decide)), if_neg (hne 0 0 (by decide) (by decide))]; exact h0
    · rw [hm, if_neg (hne 8 8 (by decide) (by decide)), if_neg (hne 8 0 (by decide) (by decide))]; exact h8

end ShrincsGolfCandidate.Bgs4.Machine.CarryCache
