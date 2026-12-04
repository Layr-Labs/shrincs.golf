import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerPlantedValues
import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerGuarded
namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity
open ShrincsGolf V3.Requests V3.SparseBlindGame V3.SecCodec PublicVerify
open UpperSecurity (fullLabel siblingLabel)
set_option maxHeartbeats 800000
set_option maxRecDepth 8500
variable {I K : Type}

/-- Per-call output-target rule established by the monitored physical lower gates. -/
def Clear (h : Hash) (w : V3.SecPlanting.Words Site) (prior : I→SampleTape.Fields) (calls : List Query) :=
  ∀a : Physical,a.admissible → a.query∈calls → OutputHit (low w) a.query a.frame.site (h a.query) →
    ∀p∈a.frame.inputs,Visible prior p.1 ∧ p.2.Matches (low w p.1)

structure TraceContext (I K : Type) where
  h : Hash
  w : V3.SecPlanting.Words Site
  prior : I→SampleTape.Fields
  calls : List Query
  input : K→Node129
  need : K→Prop
  clear : Clear h w prior calls

def readLabel (short : Bool) (x : Node129) := if short then siblingLabel x else fullLabel x
def TraceContext.Checks (c : TraceContext I K) (e : Expr K) (s : Site) (short : Bool) :=
  e.Allowed c.h c.input (·∈c.calls) → Visible c.prior s →
    (readLabel short (e.value c.h c.input)).Matches (low c.w s) → ∀k∈e.labels,c.need k

def TraceContext.val (c : TraceContext I K) (e : Expr K) := e.value c.h c.input

theorem leaf_back (c : TraceContext I K) (k : K) (s : Site) (b : Bool)
    (known : Visible c.prior s→c.need k) : c.Checks (.label k) s b := by
  intro _ seen _ j m
  obtain rfl:=List.mem_singleton.mp m
  exact known seen

theorem wide_hit (g : V3.BlindCore.Table Site) (q : Query) (s : Site) (y : BitVec 256)
    (wide : wideOutput q=true) (ok : (fullLabel (loNode129 y)).Matches (g s)) : OutputHit g q s y := by
  change (V3.BlindCore.resolveTarget g (.inl (s,wideOutput q))).Hit y
  rw [wide]
  change y.extractLsb' 0 129=g s
  change g s=flatten (loNode129 y) at ok
  exact ((UpperSecurity.flatten_encode _).trans (encodeNode129_loNode129 y)).symm.trans ok.symm

theorem short_hit (g : V3.BlindCore.Table Site) (q : Query) (s : Site) (y : BitVec 256)
    (wide : wideOutput q=false) (ok : (siblingLabel (Frames.asWide (loNode y))).Matches (g s)) : OutputHit g q s y := by
  change (V3.BlindCore.resolveTarget g (.inl (s,wideOutput q))).Hit y
  rw [wide]
  change y.extractLsb' 0 128=(g s).extractLsb' 0 128
  change (g s).extractLsb' 0 128=encodeNode (loNode y) at ok
  exact (encodeNode_loNode y).symm.trans ok.symm

theorem back_single (c : TraceContext I K) (a : Physical) (yes : a.admissible) (f : Unary) (e : Expr K)
    (s : Site) (bi : Bool) (incoming : c.Checks e s bi)
    (req : a.query=f.query (c.val e)) (wide : wideOutput a.query=true)
    (parent : (s,readLabel bi (c.val e))∈a.frame.inputs) : c.Checks (.single f e) a.frame.site false := by
  intro calls _ out
  have read : a.query∈c.calls:=req ▸ calls.2
  have hit:=wide_hit (low c.w) a.query a.frame.site (c.h a.query) wide (req ▸ out)
  have previous:=c.clear a yes read hit _ parent
  exact incoming calls.1 previous.1 previous.2

theorem back_pair (c : TraceContext I K) (a : Physical) (yes : a.admissible) (f : Binary) (x y : Expr K)
    (s t : Site) (bs bt : Bool) (l : c.Checks x s bs) (r : c.Checks y t bt)
    (req : a.query=f.query (c.val x) (c.val y)) (width : wideOutput a.query=!(decide f.short))
    (left : (s,readLabel bs (c.val x))∈a.frame.inputs)
    (right : (t,readLabel bt (c.val y))∈a.frame.inputs) : c.Checks (.join f x y) a.frame.site (decide f.short) := by
  intro calls _ out k mem
  have read : a.query∈c.calls:=req ▸ calls.2.2
  have hit : OutputHit (low c.w) a.query a.frame.site (c.h a.query) := by
    by_cases sh:f.short
    · have width' : wideOutput a.query=false:=by simpa only [sh,decide_true,Bool.not_true] using width
      apply short_hit _ _ _ _ width'
      rw [req]
      simpa only [sh,decide_true,readLabel,if_true,Expr.value,project,TraceContext.val] using out
    · have width' : wideOutput a.query=true:=by simpa only [sh,decide_false,Bool.not_false] using width
      apply wide_hit _ _ _ _ width'
      rw [req]
      simpa only [sh,decide_false,readLabel,Bool.false_eq_true,if_false,Expr.value,project,TraceContext.val] using out
  have previous:=c.clear a yes read hit
  rcases List.mem_append.mp mem with m|m
  · exact l calls.1 (previous _ left).1 (previous _ left).2 k m
  · exact r calls.2.1 (previous _ right).1 (previous _ right).2 k m
end ShrincsGolfCandidate.Sparse2928.LowerSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.back_pair
