import ShrincsGolfCandidate.ShrincsSecurityLabelPolicy
import ShrincsGolfCandidate.ShrincsSecurityQueryPath
/-! Exact fixed-table label accesses of the disclosure signer and their closure under the permitted WOTS prefixes. -/
namespace ShrincsGolfCandidate.ShrincsSecurityLabelAccess
open ShrincsGolf OracleSpec OracleComp SLHDSA ShrincsSecurityDigestSignature ShrincsSecurityLabelSign ShrincsSecurityHashSites
open ShrincsSecurityQueryPath ShrincsSecurityLabelPolicy
open ShrincsSecurityXmssPayload (Pos)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
abbrev Spec := Source →ₒ Node
abbrev Program := OracleComp Spec
abbrev ask (u : Source) : Program Node := query (spec:=Spec) u

private theorem pure_path {α : Type} (g : Table) (x : α) : path g (pure x : Program α) = [] := rfl
private theorem ask_path (g : Table) (u : Source) : path g (ask u) = [u] := rfl
private theorem ask_value (g : Table) (u : Source) : evalWithAnswerFn g (ask u) = g u := rfl

private theorem ofFn_iff {α : Type} (g : Table) {n : Nat} (f : Fin n → Program α) (u : Source) : u ∈ path g (Vector.ofFnM f) ↔ ∃ i, u ∈ path g (f i) := by
  constructor
  · induction n with
    | zero => simp [path]
    | succ n ih =>
      rw [Vector.ofFnM_succ,bind_path,bind_path]; simp only [List.mem_append]; intro h
      rcases h with old | last | never
      · obtain ⟨i,hi⟩ := ih (fun i => f i.castSucc) old; exact ⟨i.castSucc,hi⟩
      · exact ⟨Fin.last n,last⟩
      · exact False.elim (List.not_mem_nil never)
  · rintro ⟨i,h⟩; exact ofFn_mem g f i h

def Forest (p : Parts) (u : Source) : Prop := ∃ i : Fin 10, u=forestSecret p i ∨ ∃ h : Fin 13, u=forestSibling p i h

def Layer (pos : Pos) (m : Node) (u : Source) : Prop := (∃ i : Fin 35, u = signedPrefix pos m i) ∨ ∃ h : Fin 9, u = xmssSibling pos h

def AllLayers (g : Table) (pos : Pos) : (n : Nat) → pos.layer.val+n=5 → Node → Source → Prop
  | 0,_,_,_ => False
  | 1,_,m,u => Layer pos m u
  | n+2,h,m,u => Layer pos m u ∨ u=nextMessage pos ∨ AllLayers g (pos.next (by change pos.layer.val+1<5; omega)) (n+1) (by simp; omega) (g (nextMessage pos)) u

theorem forest (g : Table) (p : Parts) (u : Source) : u ∈ path g (fors ask p) ↔ Forest p u := by
  unfold fors Forest; rw [ofFn_iff]; apply exists_congr; intro i
  rw [bind_path,bind_path]; simp only [List.mem_append,pure_path,List.not_mem_nil,or_false,ofFn_iff,ask_path,List.mem_singleton]

theorem layer (g : Table) (pos : Pos) (m : Node) (u : Source) : u ∈ path g (xmss ask pos m) ↔ Layer pos m u := by
  unfold xmss Layer; rw [bind_path,bind_path]; simp only [List.mem_append,pure_path,List.not_mem_nil,or_false,ofFn_iff,ask_path,List.mem_singleton]

private theorem all_layers (g : Table) (pos : Pos) (n : Nat) (h : pos.layer.val+n=5) (m : Node) (u : Source) :
    u ∈ path g (layers ask pos n h m) ↔ AllLayers g pos n h m u := by
  induction n using Nat.twoStepInduction generalizing pos m with
  | zero => simp [layers,AllLayers,path]
  | one => rw [layers,AllLayers,bind_path]; simpa only [List.mem_append,pure_path,List.not_mem_nil,or_false] using layer g pos m u
  | more n _ ih =>
    rw [layers,AllLayers,bind_path,bind_path,bind_path]
    simp only [List.mem_append,pure_path,List.not_mem_nil,or_false,layer,ask_path,List.mem_singleton,ask_value,ih]

def Access (g : Table) (d : BitVec 256) (u : Source) : Prop :=
  let p := ShrincsSecurityDigestSemantics.digest d
  let pos := LayerPosition.initial ShrincsSha2.validated p
  Forest p u ∨ u=atPos pos ∨ AllLayers g pos 5 (by rfl) (g (atPos pos)) u

theorem signature (g : Table) (r d : BitVec 256) (u : Source) : u ∈ path g (labelSign ask r d) ↔ Access g d u := by
  rw [labelSign,bind_path,bind_path,bind_path]
  simp only [List.mem_append,pure_path,List.not_mem_nil,or_false,forest,ask_path,List.mem_singleton,ask_value,all_layers,Access,initial]

private theorem layer_allowed (hs : List Parts) (g : Table) (pos : Pos) (u : Source) (h : Layer pos (g (atPos pos)) u) : Allowed hs g u := by
  rcases h with ⟨i,rfl⟩ | ⟨i,rfl⟩; exact signed _ _ _ _; exact xmss_sibling _ _ _ _

private theorem layers_allowed (hs : List Parts) (g : Table) (pos : Pos) (n : Nat) (h : pos.layer.val+n=5) (u : Source)
    (hit : AllLayers g pos n h (g (atPos pos)) u) : Allowed hs g u := by
  induction n using Nat.twoStepInduction generalizing pos with
  | zero => exact False.elim hit
  | one => exact layer_allowed _ _ _ _ hit
  | more n _ ih =>
    rcases hit with here | rfl | there
    · exact layer_allowed _ _ _ _ here
    · trivial
    · apply ih (pos.next (by change pos.layer.val+1<5; omega)) (by simp; omega); rw [next]; exact there

theorem allowed (hs : List Parts) (g : Table) (r d : BitVec 256) (u : Source) (hp : ShrincsSecurityDigestSemantics.digest d ∈ hs)
    (h : u ∈ path g (labelSign ask r d)) : Allowed hs g u := by
  rcases (signature g r d u).mp h with ⟨i,rfl|⟨k,rfl⟩⟩ | rfl | later
  · exact forest_secret _ _ _ hp _
  · exact forest_sibling _ _ _ _ _
  · rw [initial]; trivial
  · exact layers_allowed _ _ _ _ _ _ later
end ShrincsGolfCandidate.ShrincsSecurityLabelAccess
#print axioms ShrincsGolfCandidate.ShrincsSecurityLabelAccess.signature
#print axioms ShrincsGolfCandidate.ShrincsSecurityLabelAccess.allowed
