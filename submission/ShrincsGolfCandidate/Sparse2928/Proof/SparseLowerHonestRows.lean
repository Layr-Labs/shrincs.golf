import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerHonestLevel
namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity.Honest
open ShrincsGolf OracleComp V3.Requests PublicSign PublicVerify
set_option maxHeartbeats 650000
set_option maxRecDepth 6500

def rowSlots (w : Words) (r : RowRef) (p : OpenRow r.shape) (o : Owner) :=
  (List.range r.shape.depth).map (guardOpen w r p o)++[guardOpen w r p o r.shape.depth]

theorem row_eq (w : Words) (base : Hash) (sk : SecretKey) (r : RowRef) (p : OpenRow r.shape) (o : Owner)
    (next : Option Table) (nt : NextTable w p.pos r next) :
    run (plantRef (Frames.seed sk) w base) (guardedRow sk r.number p o.addr next)=
      (rowNode w r (domain p.pos o) 0 0,rowSlots w r p o) := by
  let h:=plantRef (Frames.seed sk) w base
  let addr:=domain p.pos o
  let d:=r.shape.depth
  let verts:=fun i : Fin (2^d)=>run h (guardedLeaf sk r.number p o.addr i.val next)
  let acc : Table × List Label:=(extend zero (fun i=>(verts i).1),[(verts p.edge).2])
  let holds:=fun (n : Nat) (t : Table)=>∀i<2^n,t i=rowNode w r addr n i
  let out:=fun k=>[guardOpen w r p o k]
  have init : holds d acc.1 := by
    intro k hk
    change extend zero (fun i : Fin (2^d)=>(verts i).1) k=_
    rw [extend,dif_pos hk]
    exact congrArg Prod.fst (leaf_eq w base sk r p o ⟨k,hk⟩ next nt)
  have last : acc.2=[guardOpen w r p o d] := by
    have rel:=congrArg Prod.snd (leaf_eq w base sk r p o p.edge next nt)
    change [(verts p.edge).2]=_
    apply congrArg (fun y=>[y])
    refine rel.trans ?_
    simp only [guardOpen,d,Nat.mod_eq_of_lt (Nat.lt_succ_self _),if_true]
    rfl
  have go:=descend h (guardLevel r.number p o.addr) holds out
    (fun a j hold=>level_eq w h (plant_gates (Frames.seed sk) w base) r p o j a hold) d (le_refl _) acc init
  rw [stages_all] at go
  have form : run h (guardedRow sk r.number p o.addr next)=
      ((run h ((List.finRange d).reverse.foldlM (guardLevel r.number p o.addr) acc)).1 0,
       (run h ((List.finRange d).reverse.foldlM (guardLevel r.number p o.addr) acc)).2) := by
    simp only [run,guardedRow,evalWithAnswerFn_bind,evalWithAnswerFn_pure,PublicKeygen.eval_gather];rfl
  change run h _=_
  rw [form]
  refine Prod.ext (go.1 0 (by decide)) ?_
  change (run h ((List.finRange d).reverse.foldlM (guardLevel r.number p o.addr) acc)).2=_
  rw [go.2,last]
  simp only [out,List.map_eq_flatMap,rowSlots,d]

def ownerNat (i : Nat) : Owner:=⟨⟨i/16%16,Nat.mod_lt _ (by decide)⟩,⟨i%16,Nat.mod_lt _ (by decide)⟩⟩
theorem ownerNat_addr (i : Nat) (hi:i<256) : (ownerNat i).addr=i := by
  simp only [ownerNat,Owner.addr,Nat.mod_eq_of_lt (show i/16<16 by omega)];omega
theorem ownerNat_of (o : Owner) : ownerNat o.addr=o := Owner.addr_injective (ownerNat_addr o.addr o.addr_lt)

theorem owners_eq (w : Words) (base : Hash) (sk : SecretKey) (r : RowRef) (p : OpenRow r.shape)
    (count : Nat) (valid:p.owner.addr<count) (next : Option Table) (nt : NextTable w p.pos r next) :
    let z:=run (plantRef (Frames.seed sk) w base) (owners sk r.number p count next)
    (∀o : Owner,o.addr<count→z.1 o.addr=rowNode w r (domain p.pos o) 0 0) ∧ z.2=rowSlots w r p p.owner := by
  simp only [run,owners,evalWithAnswerFn_bind,evalWithAnswerFn_pure,PublicKeygen.eval_gather]
  constructor
  · intro o lim
    rw [extend,dif_pos lim]
    exact congrArg Prod.fst (row_eq w base sk r p o next nt)
  · rw [extend,dif_pos valid]
    exact congrArg Prod.snd (row_eq w base sk r p p.owner next nt)

end ShrincsGolfCandidate.Sparse2928.LowerSecurity.Honest
