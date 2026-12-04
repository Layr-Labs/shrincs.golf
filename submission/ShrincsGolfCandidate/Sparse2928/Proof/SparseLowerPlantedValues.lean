import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerOverlay
import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperPlantedValues
namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity
open ShrincsGolf OracleComp OracleSpec V3.Requests V3.SparseBlindGame V3.SecCodec PublicVerify PublicSign
open UpperSecurity (fullLabel)
set_option maxHeartbeats 850000
set_option maxRecDepth 8500

theorem plant_at (key : Node) (w : V3.SecPlanting.Words Site) (res : Hash) (r : PlantRow)
    (ok : r.admissible) (grounded : r.frame.Matches (low w)) : plantRef key w res (r.query key)=w r.frame.site := by
  unfold plantRef V3.SecBlindGame.reference
  rw [plant_decode_row key r ok]
  exact (if_pos (show (leanFrame r.frame).Matches (low w) from grounded)).trans (word_split w _).symm

theorem planted_seed (key : Node) (w : V3.SecPlanting.Words Site) (base : Hash) (r : RowRef) (addr : Word) (i : Fin 16) :
    plantRef key w base (Frames.seedRequest key 1 r.number i 0 addr)=w (.seed r.number addr i) :=
  plant_at key w base (.seed r.number addr i) True.intro (fun _ m=>by cases m)

def ProperIndex (r : RowRef) (j : Coordinate r.shape) (i : Fin 16) :=
  i.val<(if j.val=r.shape.depth then 2^j.val else 2^(j.val+1))

theorem chain_succ (r : RowRef) (t : Word) (i : Fin 16) (j : Coordinate r.shape) (k : Fin 12) :
    chainAt r t i j (k.val+1)=.step r.number t i ⟨j.val%5,Nat.mod_lt _ (by decide)⟩ k := by
  simp [chainAt,Nat.mod_eq_of_lt k.isLt]

theorem chain_end (r : RowRef) (t : Word) (i : Fin 16) (j : Coordinate r.shape) :
    chainAt r t i j (r.shape.caps j)=endpoint r t i j := by
  have positive:=(shape_bounds r j).2.1
  simp only [chainAt,if_neg (Nat.ne_of_gt positive),endpoint]

abbrev FullKnown (w : V3.SecPlanting.Words Site) (s : Site) (x : Node129) := (fullLabel x).Matches (low w s)
def IsPlanted (h : Hash) (w : V3.SecPlanting.Words Site) := ∀a : Physical,a.admissible→a.frame.Matches (low w)→h a.query=w a.frame.site

theorem plant_gates (key : Node) (w : V3.SecPlanting.Words Site) (base : Hash) : IsPlanted (plantRef key w base) w :=
  fun a valid grounded=>plant_at key w base (.gate a) valid grounded

theorem planted_walk (w : V3.SecPlanting.Words Site) (h : Hash) (gates : IsPlanted h w)
    (r : RowRef) (t : Word) (i : Fin 16) (j : Coordinate r.shape) (ix : ProperIndex r j i)
    (k n : Nat) (x : Node129) (bound : k+n≤r.shape.caps j) (start : FullKnown w (chainAt r t i j k) x) :
    FullKnown w (chainAt r t i j (k+n)) (Frames.walk h 3 r.number i j.val t k x n) := by
  induction n generalizing k x with
  | zero=>exact start
  | succ n ih=>
    have sz:=(shape_bounds r j).2.2
    let b : Fin 12:=⟨k,by omega⟩
    let a:=Physical.step r t i j b x
    have known : a.frame.Matches (low w) := by
      intro p m;change p∈[_] at m;obtain rfl:=List.mem_singleton.mp m;exact start
    have applied:=gates a ⟨by change k<r.shape.caps j;omega,ix⟩ known
    have next : FullKnown w (chainAt r t i j (k+1)) (loNode129 (h a.query)) := by
      rw [show k+1=b.val+1 from rfl,chain_succ,applied]
      exact UpperSecurity.wide_answer _
    rw [show k+(n+1)=k+1+n by omega]
    exact ih (k+1) _ (by omega) next
end ShrincsGolfCandidate.Sparse2928.LowerSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.planted_walk
