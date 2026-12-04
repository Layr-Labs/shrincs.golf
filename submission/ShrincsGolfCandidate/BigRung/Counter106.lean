import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.FinCases

namespace ShrincsGolfCandidate.BigRung.Counter106

/-- The digest counter followed by the four hypertree counters. -/
structure Five where
  f : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq, Repr

/-- Five ten-bit low quotients and one 29-bit mixed high rank. -/
structure Field where
  f : BitVec 10
  a : BitVec 10
  b : BitVec 10
  c : BitVec 10
  d : BitVec 10
  r : BitVec 29
  deriving DecidableEq, Repr

def Five.list (n : Five) : List Nat := [n.a,n.b,n.c,n.d]
def remainders (d : Nat) (cs : List Nat) : Five :=
  ⟨d,cs.getD 0 0,cs.getD 1 0,cs.getD 2 0,cs.getD 3 0⟩

def hi (n : Nat) := n/108544
def low (n : Nat) := BitVec.ofNat 10 (n/106)
def join (l : BitVec 10) (h r : Nat) := 106*(l.toNat+1024*h)+r%106

def highs (n : Five) : Five := ⟨hi n.f,hi n.a,hi n.b,hi n.c,hi n.d⟩
def rank (n : Five) := n.f+164*(n.a+41*(n.b+39*(n.c+36*n.d)))
def split (r : Nat) : Five :=
  ⟨r%164,(r/164)%41,(r/6724)%39,(r/262236)%36,r/9440496⟩

def Fits (v : Five) : Prop := let h := highs v
  h.f<164 ∧ h.a<41 ∧ h.b<39 ∧ h.c<36 ∧ rank h<2^29
instance (x : Five) : Decidable (Fits x) := by unfold Fits; infer_instance

def put (n : Five) : Field :=
  ⟨low n.f,low n.a,low n.b,low n.c,low n.d,BitVec.ofNat 29 (rank (highs n))⟩
def read (w : Field) (r : Five) : Five :=
  let h := split w.r.toNat
  ⟨join w.f h.f r.f,join w.a h.a r.a,join w.b h.b r.b,join w.c h.c r.c,join w.d h.d r.d⟩

private theorem split_rank (h : Five) (f : h.f<164) (a : h.a<41) (b : h.b<39) (c : h.c<36) :
    split (rank h)=h := by
  cases h
  dsimp only at *
  simp only [rank,split,Five.mk.injEq]
  omega

private theorem rank_split (r : Nat) : rank (split r)=r := by
  simp only [rank,split]; omega

@[simp] theorem lo_join (l : BitVec 10) (h r : Nat) : low (join l h r)=l := by
  apply BitVec.eq_of_toNat_eq
  have b:=l.isLt
  simp only [low,join,BitVec.toNat_ofNat]
  omega
@[simp] theorem hi_join (l : BitVec 10) (h r : Nat) : hi (join l h r)=h := by
  have b:=l.isLt; unfold hi join; omega
@[simp] theorem join_split (n : Nat) : join (low n) (hi n) n=n := by
  simp only [join,hi,low,BitVec.toNat_ofNat]; omega

theorem fits_of_bounds (x : Five) (f : x.f<17801216) (a : x.a<4450304) (b : x.b<4233216)
    (c : x.c<3907584) (d : x.d<5969920) : Fits x := by
  simp only [Fits,highs,rank,hi]; omega

theorem put_read (w : Field) (k : Five) : put (read w k)=w := by
  cases w with
  | mk f a b c d r =>
    simp only [put,highs,read,lo_join,hi_join]
    change Field.mk f a b c d (BitVec.ofNat 29 (rank (split r.toNat))) = _
    simp [rank_split]

theorem read_put (v : Five) (h : Fits v) : read (put v) v=v := by
  obtain ⟨f,a,b,c,lt⟩ := h
  simp only [read,put,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt,split_rank _ f a b c]
  simp only [highs,join_split]

theorem fits_read (w : Field) (k : Five) : Fits (read w k) := by
  simp only [Fits,highs,read,hi_join]
  change (split w.r.toNat).f<164 ∧ (split w.r.toNat).a<41 ∧
    (split w.r.toNat).b<39 ∧ (split w.r.toNat).c<36 ∧ rank (split w.r.toNat)<2^29
  rw [rank_split]
  exact ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),
    Nat.mod_lt _ (by decide),w.r.isLt⟩

theorem bounds (w : Field) (r : Five) :
    (read w r).f<2^25 ∧ (read w r).a<2^23 ∧ (read w r).b<2^23 ∧
      (read w r).c<2^23 ∧ (read w r).d<2^23 := by
  have hf := w.f.isLt; have ha:=w.a.isLt; have hb:=w.b.isLt
  have hc:=w.c.isLt; have hd:=w.d.isLt; have hr:=w.r.isLt
  simp only [read,join,split]
  omega

theorem quot (w : Field) (r : Five) :
    let u := read w r; let v := read w (remainders 0 [])
    u.f/106=v.f/106 ∧ u.a/106=v.a/106 ∧ u.b/106=v.b/106 ∧
      u.c/106=v.c/106 ∧ u.d/106=v.d/106 := by
  dsimp [read,join,remainders]; omega

theorem residual (w : Field) (r : Five) :
    let n := read w r
    n.f%106=r.f%106 ∧ n.a%106=r.a%106 ∧ n.b%106=r.b%106 ∧ n.c%106=r.c%106 ∧ n.d%106=r.d%106 := by
  dsimp [read,join]; omega

end ShrincsGolfCandidate.BigRung.Counter106
