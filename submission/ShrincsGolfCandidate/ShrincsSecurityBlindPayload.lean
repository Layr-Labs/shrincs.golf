import ShrincsGolfCandidate.ShrincsSecurityCircuitCache
/-! Compare an addressed SHA2 request with the disclosed parents of its honest site. An attempted hidden input names one address and one value. -/
namespace ShrincsGolfCandidate.ShrincsSecurityBlindPayload
open ShrincsGolf ShrincsSecurityHashSites ShrincsSecurityHashProgram
open ShrincsSecurityCandidateTargets (wire)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

abbrev Node := ShrincsSha2.Node
abbrev Values := Source → Node
abbrev Seen := Source → Option Node

inductive Comparison where
  | different
  | known
  | guess (parent : Source) (value : Node)

def inspect (seen : Seen) : List Source → List Node → Comparison
  | [], [] => .known
  | [], _::_ | _::_, [] => .different
  | u::us, x::xs => match seen u with
    | none => .guess u x
    | some y => if y = x then inspect seen us xs else .different

def Sound (truth : Values) (seen : Seen) := ∀ u y, seen u = some y → truth u = y

def agrees (truth : Values) (seen : Seen) (parents : List Source) (xs : List Node) : Comparison → Prop
  | .different => xs ≠ parents.map truth
  | .known => xs = parents.map truth
  | .guess u x => u ∈ parents ∧ seen u = none ∧ (xs = parents.map truth → x = truth u)

theorem inspect_sound (truth : Values) (seen : Seen) (hs : Sound truth seen) (parents : List Source) (xs : List Node) :
    agrees truth seen parents xs (inspect seen parents xs) := by
  induction parents generalizing xs with
  | nil => cases xs <;> simp [inspect,agrees]
  | cons u us ih =>
    cases xs with
    | nil => simp [inspect,agrees]
    | cons x xs =>
      cases h : seen u with
      | none => simp [inspect,agrees,h]; exact fun hx _ => hx
      | some y =>
        have eq := hs u y h
        by_cases hy : y = x
        · subst y
          simp only [inspect,h]
          have ht := ih xs
          cases z : inspect seen us xs <;> rw [z] at ht <;> simp_all [agrees]
        · simp [inspect,agrees,h,hy,eq,Ne.symm hy]

noncomputable def frame (q : Query) : Option (Site × List Node) :=
  @dite _ (∃ d : Site × List Node, wire (coordinate d.1 d.2) = q) (Classical.propDecidable _)
    (fun h => some h.choose) (fun _ => none)

theorem frame_wire (v : Site) (xs : List Node) : frame (wire (coordinate v xs)) = some (v,xs) := by
  unfold frame
  have h : ∃ d : Site × List Node, wire (coordinate d.1 d.2) = wire (coordinate v xs) := ⟨(v,xs),rfl⟩
  rw [dif_pos h]; exact congrArg some (Prod.ext (request_unique h.choose_spec).1 (request_unique h.choose_spec).2)

theorem frame_sound {q : Query} {v : Site} {xs : List Node} (h : frame q = some (v,xs)) : wire (coordinate v xs) = q := by
  unfold frame at h
  split at h
  · rename_i he; exact (congrArg (fun d : Site × List Node => wire (coordinate d.1 d.2)) (Option.some.inj h)).symm.trans he.choose_spec
  · contradiction

def truth (sk : Secrets) (rs : Rows) : Values := Sum.elim sk (fun u => low (rs u))

theorem hidden (sk : Secrets) (rs : Rows) (seen : Seen) (hs : Sound (truth sk rs) seen)
    (v : Site) (xs : List Node) :
    match inspect seen (inputs v) xs with
    | .different => ShrincsSecurityCircuitCache.lookup sk rs (wire (coordinate v xs)) = none
    | .known => ShrincsSecurityCircuitCache.lookup sk rs (wire (coordinate v xs)) = some (rs v)
    | .guess u x => seen u = none ∧
        (x ≠ truth sk rs u → ShrincsSecurityCircuitCache.lookup sk rs (wire (coordinate v xs)) = none) := by
  have h := inspect_sound (truth sk rs) seen hs (inputs v) xs
  cases he : inspect seen (inputs v) xs with
  | different => rw [he] at h; exact ShrincsSecurityCircuitCache.alternative sk rs v xs h
  | known => rw [he] at h; change xs = payload sk rs v at h; rw [h]; exact ShrincsSecurityCircuitCache.canonical sk rs v
  | guess u x =>
    rw [he] at h
    exact ⟨h.2.1,fun ne => ShrincsSecurityCircuitCache.alternative sk rs v xs (fun hx => ne (h.2.2 hx))⟩

end ShrincsGolfCandidate.ShrincsSecurityBlindPayload
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindPayload.hidden
