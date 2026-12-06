import ShrincsGolfCandidate.Caps2833.Forest.PublicCheckedEdge
import ShrincsGolfCandidate.Caps2833.Forest.PublicReadTerm
import ShrincsGolfCandidate.Caps2833.Forest.PublicFields

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address Blind PacketWords F5_2871.SecPlanting F5_2871.SecTransfer
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical

theorem arg_at (a:Address) (x:Input) (causal:x.before rank a=true):forestArg a x=term x:=by
  cases x with
  | zero|guard=>rfl
  | oracle m loc=>have h:rank loc<rank a:=of_decide_eq_true causal;exact if_pos h

theorem node_edge {E:Finset Query} {t:Table Vertex} {b:Words E} {s:Cache Vertex} (ctx:OriginsAt E t b s)
    (a:Address) (n:Node) (chosen:candidate a=some n) (live:admissible rank a n) (isForest:forestKind (a.1.toNat%256)=true)
    (x y:Nat) (fx:x<(if n.top then 2^128 else 2^129)) (fy:y<(if n.top then 2^128 else 2^129))
    (l:Fits (term n.x) x) (r:Fits (term n.y) y)
    (memo:let q:=nodeQuery (flat n.p) n.tag x y n.top; s.memo q=some (originHash E t b q))
    (eq:let q:=nodeQuery (flat n.p) n.tag x y n.top;let m:=decide (a.1.toNat%256=20)
        project m (originHash E t b q)=project m (publicAt t a)) :
    Evident t s.seen (term n.x) x ∧ Evident t s.seen (term n.y) y:=by
  have sel:checkedNode rank a=some n:=by simp [checkedNode,filterNode,chosen,live]
  have lx:=arg_at a n.x live.2.1;have ry:=arg_at a n.y live.2.2
  let inp:Payload n.top:=(⟨x,fx⟩,⟨y,fy⟩)
  have res:=checked_edge ctx a n sel isForest inp (lx ▸ l) (ry ▸ r) memo (by
    dsimp only at eq ⊢;by_cases k:a.1.toNat%256=20 <;>simp only [k,decide_true,decide_false,if_true,if_false] at eq ⊢ <;>exact eq)
  exact ⟨lx ▸ res.2.1,ry ▸ res.2.2⟩

theorem outer_data (p:F5Caps2833.Address.Position) (l i:Nat) :
    (outerNode p l i).x=topInput p (l+1) (2*i) ∧ (outerNode p l i).y=topInput p (l+1) (2*i+1):=by
  exact ⟨rfl,rfl⟩

theorem outer_fit (p:F5Caps2833.Address.Position) (l i x:Nat):Fits (term (topInput p l i)) x:=by
  unfold topInput;split <;>trivial

abbrev outerWidth (p:F5Caps2833.Address.Position) (l:Nat):Nat:=if l+1=3+(canonical p).route.toNat then 2^129 else 2^128

theorem outer_edge {E:Finset Query} {t:Table Vertex} {b:Words E} {s:Cache Vertex} (ctx:OriginsAt E t b s)
    (p:F5Caps2833.Address.Position) (l i:Nat) (height:l<3+(canonical p).route.toNat) (slot:i<2^l)
    (x y:Nat) (fx:x<outerWidth p l) (fy:y<outerWidth p l)
    (memo:let q:=nodeQuery (flat p) (outerTag l i) x y (decide (¬l+1=3+(canonical p).route.toNat));s.memo q=some (originHash E t b q))
    (eq:let q:=nodeQuery (flat p) (outerTag l i) x y (decide (¬l+1=3+(canonical p).route.toNat));
        project true (originHash E t b q)=project true (publicAt t (headerSite (outerTag l i) (flat p)))):
    Evident t s.seen (term (topInput p (l+1) (2*i))) x ∧ Evident t s.seen (term (topInput p (l+1) (2*i+1))) y:=by
  let a:=headerSite (outerTag l i) (flat p)
  let n:=outerNode p l i
  have ll:l<4:=by cases e:(canonical p).route <;>simp [e] at height <;>omega
  have ii:i<16:=lt_of_lt_of_le slot (Nat.pow_le_pow_right (by decide) (by omega : l≤4))
  have geom:=outer_parts l i ll ii
  have tag:a.1.toNat%256=20:=by change ((outerTag l i)%2^64)%256=20;rw [Nat.mod_eq_of_lt geom.1];exact geom.2.1
  have modes:(if n.top then 2^128 else 2^129)=outerWidth p l:=by unfold n outerNode outerWidth;split <;>simp_all
  obtain ⟨left,right⟩:=outer_data p l i
  have pair:=node_edge ctx a n (select_outer p l i height slot) (outer_order p l i height slot) (by rw [tag];decide) x y
    (modes ▸ fx) (modes ▸ fy) (left ▸ outer_fit ..) (right ▸ outer_fit ..) memo (by dsimp only;rw [tag];exact eq)
  exact ⟨left ▸ pair.1,right ▸ pair.2⟩
#print axioms outer_edge
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
