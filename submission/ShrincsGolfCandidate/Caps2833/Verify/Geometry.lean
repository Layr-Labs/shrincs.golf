import ShrincsGolfCandidate.Caps2833.Logical.GateMass

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Verify.Geometry
open Logical F5Caps2833
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def consumed (l : Fin 4) := match l.val with | 0=>0 | 1=>10 | 2=>20 | _=>29
def rest (p : Position) (l : Fin 4) := (if route p then 37 else 38)-consumed l
def word (p : Position) (l : Fin 4) := Address.loc p / 2^consumed l

theorem threshold (p : Position) : decide (31≤Address.flat p/2^31)=route p ∧
    (if route p then Address.flat p-33285996544 else Address.flat p)=Address.loc p := by
  have t:=p.1.isLt
  have b:=p.2.isLt
  by_cases d : Address.deep p
  · have rd:route p=false:=by change decide (124≤p.1.val)=false;exact decide_eq_false (by exact Nat.not_le.mpr d)
    obtain ⟨eq,sm⟩:=Address.local_deep p d
    rw [rd,←eq]
    exact ⟨decide_eq_false (by omega),rfl⟩
  · have rd:route p=true:=by change decide (124≤p.1.val)=true;exact decide_eq_true (by unfold Address.deep at d;omega)
    obtain ⟨eq,lo,hi⟩:=Address.local_short p d
    rw [rd,eq];exact ⟨decide_eq_true (by omega),by simp⟩

theorem at_layer (p : Position) (l : Fin 4) :
    let h:=(params (route p) l.val).height
    let idx:=word p l % 2^h
    let remaining:=rest p l-h
    let parent:=word p l / 2^h
    (if remaining=0 then 0 else 2^remaining+parent)=treeId p l ∧
    idx+(if l.val=3 ∧ route p then 62 else 0)=leafId p l ∧
    idx=pathIndex p l ∧ (if l.val=3 then 9-h else 0)=firstLevel p l := by
  have t:=p.1.isLt;have b:=p.2.isLt
  by_cases d:p.1.val<124 <;>fin_cases l <;>
    simp [word,rest,consumed,params,treeId,leafId,pathIndex,firstLevel,Address.physical,Address.afterSize,
      Address.flag,Address.stride,Address.heightSize,Address.deep,Address.loc,route,d,
      show (124≤p.1.val) ↔ ¬p.1.val<124 by omega] <;>omega

theorem advance (p : Position) (l : Fin 4) (last:l.val<3) :
    let next : Fin 4:=⟨l.val+1,by omega⟩
    word p l / 2^(params (route p) l.val).height=word p next ∧
    rest p l-(params (route p) l.val).height=rest p next := by
  have choice:l.val=0 ∨ l.val=1 ∨ l.val=2:=by omega
  rcases choice with h|h|h <;>cases r:route p <;>
    simp [word,r,rest,consumed,params,h,Nat.div_div_eq_div_mul]

#print axioms at_layer
end ShrincsGolfCandidate.Caps2833.Verify.Geometry
