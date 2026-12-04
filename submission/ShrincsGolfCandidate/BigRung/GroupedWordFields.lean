import ShrincsGolfCandidate.BigRung.GroupedWire

namespace ShrincsGolfCandidate.BigRung.GroupedWire

set_option maxRecDepth 8000

def tailCounters (x : BitVec 256) : Counter106.Five :=
  ⟨(x.extractLsb' 0 25).toNat,(x.extractLsb' 25 23).toNat,(x.extractLsb' 48 23).toNat,
    (x.extractLsb' 71 23).toNat,(x.extractLsb' 94 23).toNat⟩

def tailFields (x : BitVec 216) : Counter106.Field :=
  ⟨x.extractLsb' 0 10,x.extractLsb' 10 10,x.extractLsb' 20 10,x.extractLsb' 30 10,
    x.extractLsb' 40 10,x.extractLsb' 50 29⟩

def shortTail (u : Counter106.Field) (high : BitVec 137) : BitVec 216 :=
  high ++ (((((u.r ++ u.d) ++ u.c) ++ u.b) ++ u.a) ++ u.f)

def longTail (f : BitVec 25) (a b c d : BitVec 23) (high : BitVec 137) (pad : BitVec 2) : BitVec 256 :=
  (((((pad ++ high) ++ d) ++ c) ++ b) ++ a) ++ f

def packTail (r : BitVec 256) : BitVec 216 := shortTail (Counter106.put (tailCounters r)) (r.extractLsb' 117 137)
def expandTail (r : BitVec 216) : BitVec 256 :=
  let v := Counter106.read (tailFields r) (Counter106.remainders 0 [])
  longTail (BitVec.ofNat 25 v.f) (BitVec.ofNat 23 v.a) (BitVec.ofNat 23 v.b) (BitVec.ofNat 23 v.c)
    (BitVec.ofNat 23 v.d) (r.extractLsb' 79 137) 0

theorem rawSlices (f : BitVec 25) (a b c d : BitVec 23) (high : BitVec 137) (pad : BitVec 2) :
    let x := longTail f a b c d high pad
    x.extractLsb' 0 25=f ∧ x.extractLsb' 25 23=a ∧ x.extractLsb' 48 23=b ∧ x.extractLsb' 71 23=c ∧
      x.extractLsb' 94 23=d ∧ x.extractLsb' 117 137=high := by
  dsimp only [longTail]
  repeat' apply And.intro
  all_goals
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and,BitVec.getLsbD_append]
    split_ifs <;> first | omega | (congr 1; omega)

theorem shortSlices (u : Counter106.Field) (high : BitVec 137) :
    let x := shortTail u high
    x.extractLsb' 0 10=u.f ∧ x.extractLsb' 10 10=u.a ∧ x.extractLsb' 20 10=u.b ∧
      x.extractLsb' 30 10=u.c ∧ x.extractLsb' 40 10=u.d ∧ x.extractLsb' 50 29=u.r ∧ x.extractLsb' 79 137=high := by
  dsimp only [shortTail]
  repeat' apply And.intro
  all_goals
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and,BitVec.getLsbD_append]
    split_ifs <;> first | omega | (congr 1; omega)

@[simp] theorem tailCounters_long (f : BitVec 25) (a b c d : BitVec 23) (hi : BitVec 137) (pad : BitVec 2) :
    tailCounters (longTail f a b c d hi pad) = ⟨f.toNat,a.toNat,b.toNat,c.toNat,d.toNat⟩ := by
  obtain ⟨f,a,b,c,d,_⟩ := rawSlices f a b c d hi pad
  unfold tailCounters; rw [f,a,b,c,d]

@[simp] theorem tailFields_short (u : Counter106.Field) (high : BitVec 137) :
    tailFields (shortTail u high) = u := by
  obtain ⟨f,a,b,c,d,r,_⟩ := shortSlices u high
  unfold tailFields; rw [f,a,b,c,d,r]

theorem packTail_fields (x : BitVec 256) :
    tailFields (packTail x) = Counter106.put (tailCounters x) := tailFields_short _ _

theorem packTail_high (x : BitVec 256) : (packTail x).extractLsb' 79 137 = x.extractLsb' 117 137 :=
  (shortSlices _ _).2.2.2.2.2.2

theorem expandTail_counters (x : BitVec 216) :
    tailCounters (expandTail x) = Counter106.read (tailFields x) (Counter106.remainders 0 []) := by
  obtain ⟨f,a,b,c,d⟩ := Counter106.bounds (tailFields x) (Counter106.remainders 0 [])
  simp only [expandTail,tailCounters_long,BitVec.toNat_ofNat,Nat.mod_eq_of_lt f,Nat.mod_eq_of_lt a,
    Nat.mod_eq_of_lt b,Nat.mod_eq_of_lt c,Nat.mod_eq_of_lt d]

theorem expandTail_high (x : BitVec 216) :
    (expandTail x).extractLsb' 117 137 = x.extractLsb' 79 137 := (rawSlices _ _ _ _ _ _ _).2.2.2.2.2

theorem pack_tail (w : Long) :
    (pack w).extractLsb' 26240 216 = packTail (w.extractLsb' 26240 256) := by
  obtain ⟨⟨slots,f,a,b,c,d,high,pad⟩,rfl⟩ := fullFields.symm.surjective w
  rw [pack_model]
  change (shortTail _ high ++ slots).extractLsb' 26240 216 =
    packTail ((longTail f a b c d high pad ++ slots).extractLsb' 26240 256)
  rw [BitVec.extractLsb'_append_eq_left,BitVec.extractLsb'_append_eq_left,packTail,tailCounters_long,
    (rawSlices f a b c d high pad).2.2.2.2.2]

theorem expand0_tail (s : Short) :
    (expand0 s).extractLsb' 26240 256 = expandTail (s.extractLsb' 26240 216) := by
  obtain ⟨⟨slots,w,high⟩,rfl⟩ := shortFields.symm.surjective s
  rw [expand0,expand_model]; dsimp only
  change (longTail _ _ _ _ _ high 0 ++ slots).extractLsb' 26240 256 =
    expandTail ((shortTail w high ++ slots).extractLsb' 26240 216)
  rw [BitVec.extractLsb'_append_eq_left,BitVec.extractLsb'_append_eq_left,expandTail,tailFields_short,
    (shortSlices w high).2.2.2.2.2.2]
  rfl

end ShrincsGolfCandidate.BigRung.GroupedWire
