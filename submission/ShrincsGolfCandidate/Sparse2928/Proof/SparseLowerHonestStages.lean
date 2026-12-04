import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerHonestOuter
import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerHonestRows
import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerLocations
namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity.Honest
open ShrincsGolf OracleComp V3.Requests PublicSign PublicVerify
set_option maxHeartbeats 650000
set_option maxRecDepth 6500
attribute [local irreducible] forestSign owners guardedRow merkle forestMiddle plantRef

def countAt (n : Nat) := if n=0 then 64 else 256
def roundAt (n : Nat) : Rounds := ⟨n%11,Nat.mod_lt _ (by decide)⟩
def midAt (n : Nat) : Fin 10 := ⟨n%10,Nat.mod_lt _ (by decide)⟩
def rootLabel (w : Words) (pos : Position) (n : Nat) (o : Owner) :=
  let y:=w (.localTree (roundAt n) (domain pos o) 0 0)
  if n=0 then Frames.asWide (loNode y) else loNode129 y
def rootsAt (w : Words) (pos : Position) (n : Nat) (tab : Table) :=
  ∀o : Owner,o.addr<countAt n→tab o.addr=rootLabel w pos n o

theorem root_agrees (w : Words) (pos : Position) (r : RowRef) (o : Owner) :
    rowNode w r (domain pos o) 0 0=rootLabel w pos r.number o := by
  have dep:=row_depth r
  have eq:roundAt r.number.val=r.number:=Fin.ext (Nat.mod_eq_of_lt r.number.isLt)
  simp only [rowNode,if_neg (show 0≠r.shape.depth by omega),i16,j4,Nat.zero_mod,
    and_true,rootLabel,eq];rfl

def rowLabels (w : Words) (t : SampleTape.Fields) (r : RowRef) :=
  rowSlots w r (r.opened t) (r.opened t).owner
def middleLabels (w : Words) (t : SampleTape.Fields) (n : Nat) :=rowLabels w t (.middle (midAt n))
def initialSlot (t : SampleTape.Fields) : Fin 64 :=
  ⟨(Owner.initial t.2.1.1 t.2.1.2).addr,by
    change t.2.1.1.val*16+t.2.1.2.val<64
    have:=t.2.1.1.isLt;have:=t.2.1.2.isLt;omega⟩
def wires (w : Words) (t : SampleTape.Fields) : List Label :=
  (rowLabels w t .terminal++(List.range 10).reverse.flatMap (middleLabels w t))++
  pathSlots (outerNode w t.1) 0 (initialSlot t) 6

theorem middle_state (w : Words) (base : Hash) (sk : SecretKey) (t : SampleTape.Fields)
    (a : Table × List Label) (s : Fin 10) (prev : rootsAt w t.1 (s.val+1) a.1) :
    let z:=run (plantRef (Frames.seed sk) w base) (forestMiddle sk t a s)
    rootsAt w t.1 s.val z.1 ∧ z.2=a.2++middleLabels w t s.val := by
  let h:=plantRef (Frames.seed sk) w base
  let p:=SampleTape.middleRow t s
  have nt : NextTable w t.1 (.middle s) (some a.1) := by
    intro o
    have eq:roundAt (s.val+1)=s.succ:=Fin.ext (Nat.mod_eq_of_lt (by omega))
    simpa only [rootLabel,eq,Nat.add_one_ne_zero,if_false] using prev o (by simpa [countAt] using o.addr_lt)
  have valid : p.owner.addr<countAt s.val := by
    by_cases iz:s.val=0
    · obtain rfl: s=0:=Fin.ext iz
      exact (initialSlot t).isLt
    · simpa only [countAt,if_neg iz] using p.owner.addr_lt
  let res:=run h (owners sk s.castSucc p (countAt s.val) (some a.1))
  have mid:=owners_eq w base sk (.middle s) p (countAt s.val) valid (some a.1) nt
  have eq : run h (forestMiddle sk t a s)=(res.1,a.2++res.2) := by
    simp only [run,forestMiddle,evalWithAnswerFn_bind,evalWithAnswerFn_pure];rfl
  dsimp only
  change rootsAt w t.1 s.val (run h (forestMiddle sk t a s)).1 ∧ (run h (forestMiddle sk t a s)).2=_
  rw [eq]
  constructor
  · intro o ho;exact (mid.1 o ho).trans (root_agrees w t.1 (.middle s) o)
  · have same : midAt s.val=s :=Fin.ext (Nat.mod_eq_of_lt s.isLt)
    simp only [middleLabels,same];exact congrArg (a.2++·) mid.2

end ShrincsGolfCandidate.Sparse2928.LowerSecurity.Honest
