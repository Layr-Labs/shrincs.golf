import ShrincsGolfCandidate.BigRung.M.Ver.VTreeGroups
import ShrincsGolfCandidate.BigRung.M.Ver.VTreeTail

namespace ShrincsGolfCandidate.BigRung.M.Ver.VTREE

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Rv (Reaches read128 DATA)

def index (s : MachineState) := (s.getMem 1280).toNat
def child (s : MachineState) (tree : Fin 4) := (s.getMem (D (1288+8*tree))).toNat
def values (s : MachineState) (tree : Fin 4) := (List.range 11).map (fun i => value s tree i)
def siblings (s : MachineState) (tree : Fin 4) := (List.range 7).map (fun i => read128 s (D (pathBase tree + 16*i)))
def prog (s : MachineState) (tree : Fin 4) (rho : ℕ) := Spec.verifyTree Spec.frozen (index s) tree (child s tree)
  (Spec.frozen.unrankCodeword rho) (values s tree,siblings s tree)

structure Pre (tree : Fin 4) (rho : ℕ) (s : MachineState) : Prop where
  a0 : s.getReg .x10 = D tree
  idx : index s < 2 ^ 39
  ct : child s tree < 128
  rank : rho < Spec.CODEWORDS
  rev : ∀ g : Fin Spec.child.k, s.getByte (D (1384+g)) = byte (Dig.UNRANK.revByte rho g)
  word : ∀ (g : Fin Spec.child.k) j, j < 4 → s.getByte (D (1392+4*g+j)) = byte (Dig.UNRANK.wordByte rho g j)
  cb : s.getMem 176 = 0 ∧ s.getMem 184 = 0
  nb : s.getMem 232 = 0 ∧ s.getMem 240 = 0 ∧ s.getMem 248 = 0
  link : (s.getReg .x1).toNat % 2 = 0

def Pre.input {tree rho s} (p : Pre tree rho s) : Input :=
  ⟨s,tree,index s,128*tree+child s tree,tree.isLt,p.idx,by have := tree.isLt; have := p.ct; omega,p.cb.1,p.cb.2⟩

theorem Pre.table {tree rho s} (p : Pre tree rho s) : Table s 0 (codeRows rho) := by
  have enc (g : Fin Spec.child.k) : Encoded s g ((Dig.UNRANK.cw rho).val g) := by
    constructor
    · rw [p.rev,Dig.UNRANK.revByte]; cases (Dig.UNRANK.cw rho).val g <;> rfl
    · intro i hi; rw [p.word g i hi,Dig.UNRANK.wordByte]; cases (Dig.UNRANK.cw rho).val g <;> rfl
  intro j hj; have h : j < Spec.child.k := by simpa [codeRows] using hj
  have elem := @List.getElem_ofFn _ _ j (Dig.UNRANK.cw rho).val hj
  rw [Nat.zero_add]; exact elem ▸ enc ⟨j,h⟩

theorem range_get {α : Type} (f : ℕ → α) (n i : ℕ) (hi : i < n) (fallback : α) :
    ((List.range n).map f).getD i fallback = f i := by
  simp [List.getD_eq_getElem?_getD,hi]

theorem start {image : Image} (B : Blocks image) (H : Hash) (tree : Fin 4) (rho : ℕ) (s : MachineState)
    (pc : s.pc = B.entry) (p : Pre tree rho s) :
    ∃ t, Reaches H image s t 20 26 [] ∧ t.pc = B.entry+80 ∧ Head p.input [] 0 0 t := by
  have ht := tree.isLt
  have ct : ctAddr s = D (1288+8*tree) := by
    rw [ctAddr,p.a0,show shl (D tree) 3 = D (tree*8) from shiftD tree 3 (by omega) (by decide),
      show (1288:Word) = D 1288 from rfl,← BitVec.ofNat_add]; congr 1; omega
  have good : accessValid (ctAddr s) 8 = true := by
    rw [ct]; simp [accessValid,rangeValid,MEMORY_BYTES,VLAYER.toNat_ofNat_lt (by omega : 1288+8*tree < 2^64)]; omega
  have gc : globalChild s = D p.input.gc := by
    rw [globalChild,p.a0,ct,show shl (D tree) 7 = D (tree*128) from shiftD tree 7 (by omega) (by decide)]
    change D (tree*128) + _ = D (128*tree+child s tree)
    have cn : s.getMem (D (1288+8*tree)) = D (child s tree) := by simp only [child,D,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    exact ((congrArg (fun w : Word => D (tree*128) + w) cn).trans (BitVec.ofNat_add _ _).symm).trans
      (congrArg D (by omega))
  have base : baseWord s = p.input.base 0 := by
    have hc := p.input.hc; have hi := p.input.hi
    have hidx : s.getMem 1280 = D p.input.idx := by simp only [Pre.input,index,D,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rw [baseWord,gc,hidx,show shl (D p.input.gc) 8 = D (p.input.gc*256) from shiftD _ 8 (by omega) (by decide)]
    apply BitVec.eq_of_toNat_eq
    change ((D p.input.idx <<< (24:ℕ)) ||| D (p.input.gc*256)).toNat = (D (Spec.wordAF 0 p.input.gc 0 p.input.idx)).toNat
    rw [BitVec.or_comm,VLAYER.or_shl _ _ _ (by rw [VLAYER.toNat_ofNat_lt (by omega)]; omega)
      (by rw [VLAYER.toNat_ofNat_lt (by omega)]; omega),VLAYER.toNat_ofNat_lt (by omega),VLAYER.toNat_ofNat_lt (by omega),
      VLAYER.toNat_ofNat_lt (by unfold Spec.wordAF; omega)]; unfold Spec.wordAF; omega
  obtain ⟨t,st,loc,tr,tm⟩ := B.start s pc good
  refine ⟨t,Reaches.of_steps st,loc,?_,?_,(tr .x18 (by decide)).trans gc,tr .x19 (by decide),(tr .x20 (by decide)).trans base,
    ?_,?_,?_,Packed.empty (tm 696),rfl,by decide⟩
  · intro r hr; change t.getReg r = s.getReg r
    apply (tr r (by cases r <;> simp [saved] at hr <;> decide)).trans
    cases r <;> simp [saved] at hr <;> rfl
  · intro a _ _ fb; rw [tm]; simp only [overlay, if_neg (show a ≠ 696 by rintro rfl; exact fb (by decide)),
      if_neg (show a ≠ 576 by rintro rfl; exact fb (by decide))]; rfl
  · have eq : t.getReg .x14 = 2064 + mul (s.getReg .x10) 288 := tr _ (by decide)
    rw [eq,p.a0]; change D 2064 + (D tree * D 288) = D (slot tree 0)
    rw [← BitVec.ofNat_mul,← BitVec.ofNat_add]; exact congrArg D (by unfold slot; omega)
  · have eq : t.getReg .x15 = mul (s.getReg .x10) 11 + 117 := tr _ (by decide)
    rw [eq,p.a0]; change D tree * D 11 + D 117 = D (bitpos tree 0)
    rw [← BitVec.ofNat_mul,← BitVec.ofNat_add]; exact congrArg D (by unfold bitpos; omega)
  · have eq : t.getMem 576 = bor (baseWord s) 10 := tm _; rw [eq,base]; rfl

def groupsProg (s : MachineState) (tree : Fin 4) (rho : ℕ) := Spec.groupsFromSig Spec.child (index s) (128*tree+child s tree) 0
  (Spec.frozen.unrankCodeword rho) (values s tree)

theorem throughGroups {image : Image} (B : Blocks image) (H : Hash) (tree : Fin 4) (rho : ℕ) (s : MachineState)
    (pc : s.pc = B.entry) (p : Pre tree rho s) :
    ∃ t, Reaches H image s t 2382 17739 (Spec.qtrace H (groupsProg s tree rho)) ∧ t.pc = B.entry+348 ∧
      Head p.input (Spec.eval H (groupsProg s tree rho)) 7 11 t := by
  obtain ⟨j,rJ,pcJ,hj⟩ := start B H tree rho s pc p
  obtain ⟨use,k,c⟩ := codeTotals rho
  have length : (codeRows rho).length = 7 := List.length_ofFn (f := (Dig.UNRANK.cw rho).val)
  obtain ⟨t,rT,pcT,ht⟩ := groups B H p.input (codeRows rho) (values s tree) hj pcJ (by rw [length])
    (by rw [use]; decide) p.table (by intro i hi; rw [use] at hi; exact (range_get _ 11 i hi 0).trans (by rw [Nat.zero_add]; rfl))
  have eq : forestActs p.input 0 (codeRows rho) (values s tree) = groupsProg s tree rho := by rw [forestActs,codeWord rho p.rank]; rfl
  rw [eq,k,c] at rT; rw [eq,use] at ht
  exact ⟨t,(rJ.trans rT).of_eq rfl rfl (by simp),pcT,by simpa only [List.nil_append] using ht⟩

end ShrincsGolfCandidate.BigRung.M.Ver.VTREE

#print axioms ShrincsGolfCandidate.BigRung.M.Ver.VTREE.throughGroups
