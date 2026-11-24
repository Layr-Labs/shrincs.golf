import ShrincsGolfCandidate.ShrincsSecurityCandidateTargets
import Mathlib.Tactic.DeriveFintype
/-! Finite, disjoint addresses and ordered inputs for the SHA2 candidate's public hash circuit. -/
namespace ShrincsGolfCandidate.ShrincsSecurityHashSites
open ShrincsGolf
open ShrincsRawOracle (addressBytes CompactFits)
open ShrincsSecurityCandidateTargets (Coordinate wire)
set_option maxHeartbeats 1000000

inductive Site where
  | chain (layer : Fin 5) (tree : BitVec 36) (leaf : BitVec 9) (chain : Fin 35) (step : Fin 15)
  | wots (layer : Fin 5) (tree : BitVec 36) (leaf : BitVec 9)
  | xmss (layer : Fin 5) (tree : BitVec 36) (height : Fin 9) (index : BitVec 9)
  | forest (tree : BitVec 36) (leaf : BitVec 9) (height : Fin 14) (index : BitVec 17)
  | roots (tree : BitVec 36) (leaf : BitVec 9)
  deriving DecidableEq, Fintype

inductive SecretSite where
  | wots (layer : Fin 5) (tree : BitVec 36) (leaf : BitVec 9) (chain : Fin 35)
  | forest (tree : BitVec 36) (leaf : BitVec 9) (index : BitVec 17)
  deriving DecidableEq, Fintype

def address : Site → SLHDSA.Adrs
  | .chain l t k i j => ⟨l.val,t.toNat,0,k.toNat,i.val,j.val⟩
  | .wots l t k => ⟨l.val,t.toNat,1,k.toNat,0,0⟩
  | .xmss l t h i => ⟨l.val,t.toNat,2,0,h.val+1,i.toNat⟩
  | .forest t k h i => ⟨0,t.toNat,3,k.toNat,h.val,i.toNat⟩
  | .roots t k => ⟨0,t.toNat,4,k.toNat,0,0⟩

def secretAddress : SecretSite → SLHDSA.Adrs
  | .wots l t k i => ⟨l.val,t.toNat,5,k.toNat,i.val,0⟩
  | .forest t k i => ⟨0,t.toNat,6,k.toNat,0,i.toNat⟩

theorem fits (v : Site) : CompactFits (address v) := by
  cases v <;> simp only [address,CompactFits,Nat.reducePow] <;> repeat' constructor <;> omega

theorem secret_fits (v : SecretSite) : CompactFits (secretAddress v) := by
  cases v <;> simp only [secretAddress,CompactFits,Nat.reducePow] <;> repeat' constructor <;> omega

theorem address_injective : Function.Injective address := by
  intro v w eq; cases v <;> cases w <;> simp_all [address,BitVec.toNat_inj,Fin.val_inj]

theorem secret_injective : Function.Injective secretAddress := by
  intro v w eq; cases v <;> cases w <;> simp_all [secretAddress,BitVec.toNat_inj,Fin.val_inj]

theorem disjoint (v : Site) (k : SecretSite) : address v ≠ secretAddress k := by
  cases v <;> cases k <;> simp [address,secretAddress]

def coordinate (v : Site) (xs : List ShrincsSha2.Node) : Coordinate := (addressBytes (address v),xs)

theorem request_unique {v w : Site} {xs ys : List ShrincsSha2.Node}
    (h : wire (coordinate v xs) = wire (coordinate w ys)) : v = w ∧ xs = ys := by
  have e := ShrincsSecurityCandidateTargets.wire_injective h
  exact ⟨address_injective (ShrincsRawEncoding.addressBytes_injective
    (ShrincsRawEncoding.compactFits_addressFits (fits v)) (ShrincsRawEncoding.compactFits_addressFits (fits w)) (congrArg Prod.fst e)),congrArg Prod.snd e⟩

def rank : Site → Nat
  | .chain _ _ _ _ j => j.val
  | .wots .. => 15
  | .xmss _ _ h _ => 16+h.val
  | .forest _ _ h _ => h.val
  | .roots .. => 14

abbrev Source := SecretSite ⊕ Site

def inputs : Site → List Source
  | .chain l t k i j => if h : j.val = 0 then [.inl (.wots l t k i)] else [.inr (.chain l t k i ⟨j.val-1,by omega⟩)]
  | .wots l t k => List.ofFn fun i : Fin 35 => .inr (.chain l t k i 14)
  | .xmss l t h i => if hz : h.val = 0 then [.inr (.wots l t (i+i)), .inr (.wots l t (i+i+1))] else
      [.inr (.xmss l t ⟨h.val-1,by omega⟩ (i+i)), .inr (.xmss l t ⟨h.val-1,by omega⟩ (i+i+1))]
  | .forest t k h i => if hz : h.val = 0 then [.inl (.forest t k i)] else
      [.inr (.forest t k ⟨h.val-1,by omega⟩ (i+i)), .inr (.forest t k ⟨h.val-1,by omega⟩ (i+i+1))]
  | .roots t k => List.ofFn fun i : Fin 10 => .inr (.forest t k 13 (BitVec.ofNat 17 i.val))

theorem earlier {a b : Site} (h : Sum.inr a ∈ inputs b) : rank a < rank b := by
  cases b with
  | chain l t k i j =>
    by_cases hz : j.val = 0 <;> simp [inputs,hz] at h
    subst a; simp [rank]; omega
  | wots l t k =>
    simp only [inputs,List.mem_ofFn,Sum.inr.injEq] at h
    obtain ⟨i,e⟩ := h; subst a; change 14 < 15; decide
  | xmss l t hgt i =>
    by_cases hz : hgt.val = 0 <;> simp [inputs,hz] at h <;> rcases h with rfl|rfl <;> simp [rank] <;> omega
  | forest t k hgt i =>
    by_cases hz : hgt.val = 0 <;> simp [inputs,hz] at h
    rcases h with rfl|rfl <;> simp [rank] <;> omega
  | roots t k =>
    simp only [inputs,List.mem_ofFn,Sum.inr.injEq] at h
    obtain ⟨i,e⟩ := h; subst a; change 13 < 14; decide

def low (row : BitVec 256) : ShrincsSha2.Node := ShrincsBytes.unpack (row.extractLsb' 0 128)

def payload (secrets : SecretSite → ShrincsSha2.Node) (rows : Site → BitVec 256) (v : Site) :=
  (inputs v).map (Sum.elim secrets (fun u => low (rows u)))

theorem payload_depends (v : Site) (sk : SecretSite → ShrincsSha2.Node) (r s : Site → BitVec 256)
    (eq : ∀ u, rank u < rank v → r u = s u) : payload sk r v = payload sk s v := by
  apply List.map_congr_left
  intro u hu; cases u with
  | inl k => rfl
  | inr a => exact congrArg low (eq a (earlier hu))

end ShrincsGolfCandidate.ShrincsSecurityHashSites
#print axioms ShrincsGolfCandidate.ShrincsSecurityHashSites.request_unique
#print axioms ShrincsGolfCandidate.ShrincsSecurityHashSites.payload_depends
