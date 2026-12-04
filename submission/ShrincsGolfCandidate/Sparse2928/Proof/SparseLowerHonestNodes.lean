import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerPlantedValues
import ShrincsGolfCandidate.Sparse2928.Proof.SparseForestReplay

namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity.Honest
open ShrincsGolf OracleComp V3.Requests PublicSign PublicVerify
set_option maxHeartbeats 600000
set_option maxRecDepth 6000
abbrev Words := V3.SecPlanting.Words Site
def i16 (n : Nat) : Fin 16 := ⟨n%16,Nat.mod_lt _ (by decide)⟩
def j4 (n : Nat) : Fin 4 := ⟨n%4,Nat.mod_lt _ (by decide)⟩

def rowNode (w : Words) (r : RowRef) (addr : Word) (n i : Nat) : Label :=
  if n=r.shape.depth then loNode129 (w (.mix r.number addr (i16 i))) else
  let y:=w (.localTree r.number addr (i16 i) (j4 n))
  if r.number.val=0 ∧ n=0 then Frames.asWide (loNode y) else loNode129 y

def atChain (w : Words) (r : RowRef) (addr : Word) (i : Nat) (j : Coordinate r.shape) (k : Nat) : Label :=
  loNode129 (w (chainAt r addr (i16 i) j k))

theorem known_eq {w : Words} {s : Site} {x : Label} (atX : FullKnown w s x) : x=loNode129 (w s) :=
  (UpperSecurity.full_matched _ _ atX).trans (UpperSecurity.full_matched _ _ (UpperSecurity.wide_answer (w s))).symm

theorem expose_eq (w : Words) (h : Hash) (pl : IsPlanted h w) (r : RowRef) (addr : Word) (i : Fin 16)
    (j : Coordinate r.shape) (ix : ProperIndex r j i) (x : Label) (start : x=loNode129 (w (chainAt r addr i j 0)))
    (v : Nat) :
    run h (expose 3 r.number i j addr x (r.shape.caps j) v)=
      (loNode129 (w (endpoint r addr i j)),loNode129 (w (chainAt r addr i j (r.shape.caps j-v)))) := by
  have a:=planted_walk w h pl r addr i j ix 0 (r.shape.caps j) x (by omega) (start ▸ UpperSecurity.wide_answer _)
  have b:=planted_walk w h pl r addr i j ix 0 (r.shape.caps j-v) x (by omega) (start ▸ UpperSecurity.wide_answer _)
  simp only [Nat.zero_add,chain_end] at a b
  simp only [run,eval_expose]
  exact Prod.ext (known_eq a) (known_eq b)

def NextTable (w : Words) (pos : Position) : RowRef→Option Table→Prop
  | .middle s,some tab => ∀o : Owner, tab o.addr=loNode129 (w (.localTree s.succ (domain pos o) 0 0))
  | .terminal,none=>True
  | _,_=>False

theorem leaf_eq (w : Words) (base : Hash) (sk : SecretKey) (r : RowRef) (p : OpenRow r.shape) (o : Owner)
    (i : Fin (2^r.shape.depth)) (next : Option Table) (nt : NextTable w p.pos r next) :
    let addr:=domain p.pos o
    let j:=Fin.last r.shape.depth
    run (plantRef (Frames.seed sk) w base) (guardedLeaf sk r.number p o.addr i next) =
      (rowNode w r addr r.shape.depth i,atChain w r addr i j (r.shape.caps j-p.word.val j)) := by
  let addr:=domain p.pos o
  let j:=Fin.last r.shape.depth
  let h:=plantRef (Frames.seed sk) w base
  have hi:i.val<16 := by exact lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by decide : 0<2) (row_depth r).2)
  let ii : Fin 16:=⟨i.val,hi⟩
  have ii_eq : i16 i.val=ii := Fin.ext (Nat.mod_eq_of_lt hi)
  have seed:=planted_seed (Frames.seed sk) w base r addr ii
  have first : loNode129 (h (Frames.seedRequest (Frames.seed sk) 1 r.number ii 0 addr))=
      loNode129 (w (chainAt r addr ii j 0)) := by
    dsimp [h];rw [seed];simp only [chainAt,j,if_true,Fin.val_last]
  have proper : ProperIndex r j ii := by simpa only [ProperIndex,j,Fin.val_last,if_true] using i.isLt
  have ex:=expose_eq w h (plant_gates (Frames.seed sk) w base) r addr ii j proper _ first (p.word.val j)
  let tip:=loNode129 (w (endpoint r addr ii j))
  let opening:=loNode129 (w (chainAt r addr ii j (r.shape.caps j-p.word.val j)))
  have eqx : evalWithAnswerFn h (expose 3 r.number i.val (Fin.last r.shape.depth).val
      (BitVec.ofNat 64 (p.pos.val+2^48*o.addr))
      (loNode129 (h (Frames.seedRequest (Frames.seed sk) 1 r.number i.val 0 (BitVec.ofNat 64 (p.pos.val+2^48*o.addr)))))
      (r.shape.caps (Fin.last r.shape.depth)) (p.word.val (Fin.last r.shape.depth))) = (tip,opening) := ex
  dsimp only
  change run h (guardedLeaf sk r.number p o.addr i.val next)=_
  simp only [run,guardedLeaf,evalWithAnswerFn_bind,evalWithAnswerFn_pure,eval_queryH,eqx,rowNode,if_true,atChain,ii_eq]
  apply congrArg (fun y => (loNode129 y,opening))
  cases r with
  | terminal =>
    cases next with
    | some tab=>contradiction
    | none=>
      let g:=Physical.terminal addr ii tip
      apply plant_at (Frames.seed sk) w base (.gate g) (show ii.val<8 from i.isLt)
      intro entry mem;change entry∈[_] at mem;obtain rfl:=List.mem_singleton.mp mem
      exact UpperSecurity.wide_answer _
  | middle s =>
    cases next with
    | none=>contradiction
    | some tab=>
      let child:=loNode129 (w (.localTree s.succ (domain p.pos (o.shift ii)) 0 0))
      have atChild : tab ((o.addr%16)*16+i.val)=child := (o.shift_addr ii) ▸ nt (o.shift ii)
      change h (Frames.pairRequest 4 s.val i.val 0 addr tip (tab ((o.addr%16)*16+i.val)))=_
      rw [atChild]
      let g:=Physical.middle s p.pos o ii tip child
      apply plant_at (Frames.seed sk) w base (.gate g) True.intro
      intro entry mem;change entry∈[_,_] at mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> exact UpperSecurity.wide_answer _

end ShrincsGolfCandidate.Sparse2928.LowerSecurity.Honest
