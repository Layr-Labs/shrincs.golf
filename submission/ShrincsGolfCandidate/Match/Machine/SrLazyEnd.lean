-- Modified 2026-12-22 (Yukon, P6a / S-MERKLE-HASH + S-ROUTE-WALK-CHILD + S-C18-WALK-POST + S-MOD91: shared Merkle hash, child-pair calc, C18/Select batchBuild hoist, caller prep, and mod91; prepareCode tail relocated into freed holes; ours): `WalkW` generalized with `PairG`/`PktG`/`LeafG`/`HashG` + shared `childPairSub`/`packSub`/`hashRedSub`/`leafCodeP6` (`take_runW` ≤ 43, `tip_run` 46, `join_run` 61; `NextPost` 84 and `192*calls` unchanged).
-- Modified 2026-12-20 (Yukon, R3B: site 1's unrolled init calls the shared init; the shared init's stores as a loop; the signer relinked -116 B; ours)
-- Modified 2026-12-21 (Yukon, P5a / S-MOD-SELECT + S-TWINS-16W: shared 20w/13w modular slot indexer and 16w twins unpack; ownerCode tail relocated into freed holes; ours): `WalkW.small` `xp ≤ 7` (`NextPost` +5, `Filling.left`/`right` `c ≤ 72`, still within `192*calls`).
-- Modified 2026-12-20 (Yukon, XO: the signer's slot pair `xori x7,x7,4; add x6,x6,x7` becomes `xori x6,x28,4` at its 6 sites (SrRead.indexCode 14 -> 13 words) and the signer is relinked; idea: gunjoh001, submission 9261ebb4 (peephole), relink ours)
-- Modified 2026-12-19 (Yukon, K18 L2: `SaveG`/`stage_runG`/`put_runG` (the save as a property); idea: RKursatV, submission 979dcf0d (change 18))
-- Modified 2026-12-19 (Yukon, K18 L1: the walk lemmas take `WalkW` (pop and put as properties; x1 = ra threaded where sp is; a put may take `xp` <= 2 more steps); idea: RKursatV, submission 979dcf0d (change 18))
-- Modified 2026-12-19 (Yukon, S-Lc: the signer's freed leaf words are cashed whole, 306 words move into the 306-word hole and the image end moves down 1,224 bytes; ours)
-- Modified 2026-12-18 (Yukon, R-p1: the grid put shares the walk's copy via an sp dispatcher)
-- R-p1: the walk is `walkBody` (143 words) and returns through `LoopBack` (keygen: its loop word; signer: `j 0x2b40` and the sp dispatcher `dispCode`); `put_back` and the fills take `back` and sp ≥ 0xf91000 (`FillOK`/`NextOK`/`LazyTop`); a put with its way back costs at most 65 (reserve 77).
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.SrLazyTree
import ShrincsGolfCandidate.Match.Machine.SrChain
import ShrincsGolfCandidate.Match.Machine.SrTopBlk
import ShrincsGolfCandidate.Match.Machine.SrRead

section E1SrLazyPut

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Z

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

shrincs_block lpA := symRun {} ((CODE_ms_search.drop 57).take 2) 0x1000#64 2
shrincs_block lpB := symRun {} ((CODE_ms_search.drop 60).take 1) 0x1000#64 1
shrincs_block lpC := symRun {} ((CODE_ms_search.drop 64).take 1) 0x1000#64 1
shrincs_block lpD := symRun {} ((CODE_ms_search.drop 66).take 1) 0x1000#64 1

variable {image : Image} {b : Word} {T : Tab} {c : Ctx}

theorem outN {rs : List (Nat × Nat)} {s t : MachineState} (h : MemEqOutside rs s t) {a : Nat} (ha : a < MEMORY_BYTES) (hr : ∀ r ∈ rs, a < r.1 ∨ r.2 ≤ a) :
    t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := h _ fun r hm => by rw [tn ha.le]; exact hr r hm

theorem Env.frameP (hT : TabOK T) {s t : MachineState} (h : Env T s) (hr : ∀ r ∈ [Reg.x2, .x18, .x19, .x20, .x21, .x22, .x23], t.getReg r = s.getReg r)
    (hm : ∀ a < MEMORY_BYTES, ¬ Scr T a → (a < 0x110000 ∨ srTabHi ≤ a) → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) : Env T t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  refine ⟨(hr _ (by decide)).trans h.sp, (hr _ (by decide)).trans h.s2, (hr _ (by decide)).trans h.s3, (hr _ (by decide)).trans h.s4, (hr _ (by decide)).trans h.s5,
    (hr _ (by decide)).trans h.s6, (hr _ (by decide)).trans h.s7, fun d hd k hk => ?_, ?_⟩
  · have h0 := hT.tb
    have h3 := hT.tbo (T.tb + 64 * d + 8 * k) (by omega) (by omega)
    exact (hm _ (by omega) h3.1 h3.2).trans (h.tab d hd k hk)
  · exact h.inp.frame hT (fun a lo up => hm a (by omega) (by unfold Scr; have := hT.F; omega) (Or.inl (by omega)))

theorem Same.env (hT : TabOK T) {A : Nat → Prop} {s t : MachineState} (hm : Same T A s t) (hA : ∀ a, A a → 0x110000 ≤ a ∧ a < srTabHi) (h : Env T s)
    (hr : ∀ r ∈ [Reg.x2, .x18, .x19, .x20, .x21, .x22, .x23], t.getReg r = s.getReg r) : Env T t :=
  Env.frameP hT h hr fun a ha h1 h2 => hm a ha h1 fun h => by have := hA a h; omega

theorem WaitAt.same {u v : MachineState} {i st : Nat} {q : List (Nat × Nat)} (h : ∀ a, v.getMem a = u.getMem a) : WaitAt T u i st q → WaitAt T v i st q := fun ⟨y, ps, w1, w2, w3, w4⟩ =>
  ⟨y, ps, w1, (h _).trans w2, (h _).trans w3, Chain.frameZ (n := ps.sum + 1) (fun j _ => h _) ps (fun j hj => Nat.lt_succ_of_le (List.single_le_sum (by simp) j hj)) w4⟩

theorem chain_lt {f : Nat} {s : MachineState} {eb : Nat} : ∀ {l : List Nat} {j : Nat}, Chain f s eb (j :: l) → ∀ k ∈ l, k < 2 ^ 16
  | [], _, _, k, hk => absurd hk List.not_mem_nil
  | x :: l, j, ⟨h1, h2⟩, k, hk => by
    rcases List.mem_cons.mp hk with rfl | hk
    · have : fld f s eb j < 2 ^ 16 := Nat.mod_lt _ (by decide)
      rw [h1] at this; simp only [hd1] at this; omega
    · exact chain_lt h2 k hk

end ShrincsGolfCandidate.S2769.Machine.Sr.Z

end E1SrLazyPut

section E1SrLazyTop

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Z

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.TreeT (call_step)
open ShrincsGolfCandidate.S2795.Machine.Specs (allClob)

set_option maxRecDepth 8000

shrincs_block l6 := symRun {} ((CODE_ms_search.drop 57).take 2) 0x1000#64 9

variable {image : Image} {b : Word} {T : Tab} {c : Ctx}

theorem have_tot : ∀ st : PSt, have' st = tot st
  | .tip _ => rfl
  | .join _ l r _ _ => by simp only [have', tot, have_tot l, have_tot r]
theorem have_init : ∀ t : Tr, have' (PSt.init t) = 0
  | .tip _ => rfl
  | .join _ _ l r => by simp [PSt.init, have', have_init l, have_init r]
theorem init_es (t : Tr) : (PSt.init t).es = [] := by cases t <;> rfl
theorem even_init : ∀ t : Tr, Even t (PSt.init t)
  | .tip _ => Nat.zero_le _
  | .join _ _ l r => ⟨Nat.zero_le _, by rw [init_es]; rfl, by rw [init_es]; rfl, even_init l, even_init r⟩
theorem most_hard : ∀ t : Tr, most t ≤ t.hardAt
  | .tip _ => le_rfl
  | .join _ n l r => by have := most_hard l; have := most_hard r; simp only [most, Tr.hardAt]; omega
theorem log2_kid {i e : Nat} (hi : 1 ≤ i) (he : e < 2) : (2 * i + e).log2 = i.log2 + 1 := by rw [Nat.log2_def, if_pos (by omega)]; congr 2; omega

end ShrincsGolfCandidate.S2769.Machine.Sr.Z

end E1SrLazyTop

section E1SrLazyEnd

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf.Riscv RiscvZkvm.Rv64

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrLazyEnd

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Packed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Scheme

set_option maxRecDepth 8000
variable {im : Image} {pc : Word}

def partners (side j : Nat) (xs : List Nat) : List (Nat × Nat) :=
  xs.map fun k => if side = 0 then (j,k) else (k,j)

def Pending (s : MachineState) (a side j other : Nat) (q : List (Nat × Nat)) : Prop :=
  (extractWord32 (s.getMem (BitVec.ofNat 64 (a+24))) 1).toNat = 1-side ∧
  ∃ xs, (extractWord32 (s.getMem (BitVec.ofNat 64 (a+32))) 0).toNat = hd1 xs ∧
    Chain 32 s other xs ∧ q = partners side j xs

def popCode : List (BitVec 32) := [0x014eee83#32, 0x03d4a023#32]
shrincs_block popBlock := symRun {} popCode 0x1000#64 2

theorem Entries.link {s : MachineState} {eb : Nat} {es : List PEnt}
    (e : Entries s eb es) {i : Nat} (hi : i < es.length) :
    (extractWord32 (s.getMem (BitVec.ofNat 64 (eb+24*i+16))) 1).toNat = fld 32 s eb i := by
  have z := e.2 i hi
  unfold fld lw at z ⊢
  simp [extractWord32, Nat.shiftRight_eq_div_pow]
  omega

theorem pop_run (hc : CodeAt im pc popCode) (s : MachineState) (hp : s.pc = pc)
    (a other side j : Nat) (ha : a%8 = 0) (az : a+64 ≤ 0x60000)
    (oa : other%8 = 0) (ol : 0x700000 ≤ other)
    (ds : List PEnt) (oz : other+24*ds.length ≤ MEMORY_BYTES)
    (p : Nat × Nat) (q : List (Nat × Nat))
    (e : Entries s other ds) (pending : Pending s a side j other (p::q))
    (base : s.getReg .x9 = BitVec.ofNat 64 a)
    (idx : Nat) (ix : idx = if side = 0 then p.2 else p.1) (lt : idx < ds.length)
    (ptr : s.getReg .x29 = BitVec.ofNat 64 (other+24*idx)) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = pc+8 ∧ RegsPreserved [.x29] s t ∧
      MemEqOutside [(a+32,a+40)] s t ∧ Pending t a side j other q := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  obtain ⟨sel,xs,_,links,eq⟩ := pending
  cases xs with
  | nil => simp [partners] at eq
  | cons i xs =>
    simp only [partners,List.map_cons,List.cons.injEq] at eq
    have xi : idx = i := by rw [ix,eq.1]; split <;> rfl
    subst i
    have link := (e.link lt).trans links.1
    have step := symRun_reloc popBlock rfl hc s hp (by
      simp only [Result.obligs,popBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr,base]
      simp only [accessValid,rangeValid, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add,
        BitVec.toNat_ofNat]
      omega)
    let t := popBlock.res.st.toState s (popBlock.res.pc.eval s + (pc - 4096#64))
    have mem (r : Word) : t.getMem r =
        if r = BitVec.ofNat 64 (a+32) then
          replaceWord32 (s.getMem (BitVec.ofNat 64 (a+32))) 0
            (extractWord32 (s.getMem (BitVec.ofNat 64 (other+24*idx+16))) 1)
        else s.getMem r := by
      simp only [t,SymState.toState_getMem,popBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,
        StoreKind.merge,base,ptr,bv_ofNat_add a 32,bv_ofNat_add (other+24*idx) 16]
      simp [UnOp.eval,LoadKind.fromWord]
    have same (r : Nat) (hz : r < MEMORY_BYTES) (ne : r ≠ a+32) :
        t.getMem (BitVec.ofNat 64 r) = s.getMem (BitVec.ofNat 64 r) := by
      rw [mem,if_neg]
      rw [← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
      exact ne
    refine ⟨t,step,bv_reloc_pc0 pc 8,SymState.regsPreserved rfl s _,?_,
      by rw [same _ (by omega) (by omega),sel],xs,?_,Chain.congr ?_ links.2,eq.2⟩
    · intro r hr
      have hh : r.toNat < a+32 ∨ a+40 ≤ r.toNat := hr _ (List.mem_cons_self ..)
      rw [mem,if_neg]
      rintro rfl
      rw [bv_ofNat_toNat_of_lt (by omega)] at hh
      omega
    · rw [mem,if_pos rfl]
      have h (w : Word) (v : BitVec 32) : extractWord32 (replaceWord32 w 0 v) 0 = v := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp [extractWord32,replaceWord32,hi]
      rw [h,link]
    · intro i hi
      have bound := Z.chain_lt links i hi
      unfold fld lw
      rw [mem,if_neg]
      rw [← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
      omega

/-- Yukon K18 L1: the pop as a property (the keygen's word 64 is `lhu`, the signer's `lwu`). -/
def PopW (im : Image) (pc : Word) : Prop :=
  ∀ (s : MachineState), s.pc = pc → ∀ (a other side j : Nat), a%8 = 0 → a+64 ≤ 0x60000 →
    other%8 = 0 → 0x700000 ≤ other → ∀ (ds : List PEnt), other+24*ds.length ≤ MEMORY_BYTES →
    ∀ (p : Nat × Nat) (q : List (Nat × Nat)), Entries s other ds → Pending s a side j other (p::q) →
    s.getReg .x9 = BitVec.ofNat 64 a → ∀ (idx : Nat), idx = (if side = 0 then p.2 else p.1) →
    idx < ds.length → s.getReg .x29 = BitVec.ofNat 64 (other+24*idx) →
    ∃ t, Steps im s 2 2 t ∧ t.pc = pc+8 ∧ RegsPreserved [.x29] s t ∧
      MemEqOutside [(a+32,a+40)] s t ∧ Pending t a side j other q

theorem pop_w (hc : CodeAt im pc popCode) : PopW im pc :=
  fun s hp a other side j ha az oa ol ds oz p q e pending base idx ix lt ptr =>
    pop_run hc s hp a other side j ha az oa ol ds oz p q e pending base idx ix lt ptr

def countCode : List (BitVec 32) := [
  0x0184e783#32, 0x00178793#32, 0x00f4ac23#32, 0x0084e803#32, 0x00179393#32,
  0x00f383b3#32, 0x00339393#32, 0x00780333#32, 0xfe830313#32]

def saveCode : List (BitVec 32) := [
  0x00d33023#32, 0x00e33423#32, 0x010c9393#32, 0x007c63b3#32, 0x00733823#32]

def ascendCode : List (BitVec 32) := [
  0x00147893#32, 0x00145413#32, 0x00641493#32, 0x012484b3#32]

shrincs_block countBlock := symRun { noAlias := true } countCode 0x1000#64 9
shrincs_block saveBlock := symRun { noAlias := true } saveCode 0x1000#64 5
shrincs_block ascendBlock := symRun {} ascendCode 0x1000#64 4

def countAt (s : MachineState) (c : Nat) :=
  (extractWord32 (s.getMem (BitVec.ofNat 64 (c+24))) 0).toNat

theorem count_run (hc : CodeAt im pc countCode) (s : MachineState) (hp : s.pc = pc)
    (c eb j : Nat) (ca : c%8 = 0) (cz : c+64 ≤ 0x60000)
    (reg : s.getReg .x9 = BitVec.ofNat 64 c) (cnt : countAt s c = j)
    (ptr : (extractWord32 (s.getMem (BitVec.ofNat 64 (c+8))) 0).toNat = eb)
    (small : j < 65535) :
    ∃ t, Steps im s 9 9 t ∧ t.pc = pc+36 ∧ RegsPreserved [.x6,.x7,.x15,.x16] s t ∧
      t.getReg .x6 = BitVec.ofNat 64 (eb+24*j) ∧ t.getReg .x15 = BitVec.ofNat 64 (j+1) ∧
      t.getReg .x16 = BitVec.ofNat 64 eb ∧ countAt t c = j+1 ∧
      extractWord32 (t.getMem (BitVec.ofNat 64 (c+24))) 1 =
        extractWord32 (s.getMem (BitVec.ofNat 64 (c+24))) 1 ∧
      MemEqOutside [(c+24,c+32)] s t := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have step := symRun_reloc countBlock rfl hc s hp (by
    simp only [Result.obligs,countBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,reg]
    simp only [accessValid,rangeValid, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  let t := countBlock.res.st.toState s (countBlock.res.pc.eval s + (pc - 4096#64))
  let v := (extractWord32 (s.getMem (s.getReg .x9 + 24#64)) 0).zeroExtend 64
  let w := (extractWord32 (s.getMem (s.getReg .x9 + 8#64)) 0).zeroExtend 64
  have va : v = BitVec.ofNat 64 j := by
    unfold v
    rw [reg,bv_ofNat_add c 24,← cnt,countAt]
    apply BitVec.eq_of_toNat_eq
    simp
  have vb : w = BitVec.ofNat 64 eb := by
    unfold w
    rw [reg,bv_ofNat_add c 8,← ptr]
    apply BitVec.eq_of_toNat_eq
    simp
  have mem (q : Word) : t.getMem q =
      if q = BitVec.ofNat 64 (c+24) then
        replaceWord32 (s.getMem (BitVec.ofNat 64 (c+24))) 0 ((v + 1#64).truncate 32)
      else s.getMem q := by
    simp only [t,v,SymState.toState_getMem,countBlock.res,memEval,
      Addr.eval,E.eval,BinOp.eval,StoreKind.merge,reg,bv_ofNat_add c 24]
    rfl
  refine ⟨t,step,bv_reloc_pc0 pc 36,SymState.regsPreserved rfl s _,?_,(congrArg (· + 1#64) va).trans (bv_ofNat_add j 1),vb,?_,?_,?_⟩
  · change w + ((((v+1#64) <<< 1) + v + 1#64) <<< 3) + 18446744073709551592#64 = _
    rw [BitVec.add_assoc ((v+1#64) <<< 1) v,va,vb,bv_ofNat_add j 1,t24,bv_ofNat_add,show eb+24*(j+1) = eb+24*j+24 by omega,
      ← bv_ofNat_add,BitVec.add_assoc]
    exact BitVec.add_zero _
  · unfold countAt
    rw [mem,if_pos rfl,va]
    have h (w : Word) (v : BitVec 32) : extractWord32 (replaceWord32 w 0 v) 0 = v := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [extractWord32,replaceWord32,hi]
    rw [h,bv_ofNat_add j 1]; simp; omega
  · rw [mem,if_pos rfl]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [extractWord32,replaceWord32,hi,show 32+i < 64 by omega,show i < 64 by omega,
      BitVec.zeroExtend, BitVec.getElem_setWidth]
    rw [show 18446744069414584320#64 = ~~~((BitVec.allOnes 32).zeroExtend 64) from rfl]
    rw [BitVec.getElem_not, BitVec.zeroExtend, BitVec.getElem_setWidth]
    simp
  · intro r hr
    have hh : r.toNat < c+24 ∨ c+32 ≤ r.toNat := hr _ (List.mem_cons_self ..)
    rw [mem,if_neg]
    rintro rfl
    rw [bv_ofNat_toNat_of_lt (by omega)] at hh
    omega

theorem save_run (hc : CodeAt im pc saveCode) (s : MachineState) (hp : s.pc = pc)
    (eb j : Nat) (ea : eb%8 = 0) (ez : eb+24*(j+1) ≤ MEMORY_BYTES)
    (e : PEnt) (ptr : s.getReg .x6 = BitVec.ofNat 64 (eb+24*j))
    (lo : s.getReg .x13 = nodeLo0 e.v) (hi : s.getReg .x14 = nodeLo1 e.v)
    (top : nodeHiBit e.v = 0)
    (l : s.getReg .x24 = BitVec.ofNat 64 e.li) (r : s.getReg .x25 = BitVec.ofNat 64 e.ri)
    (hl : e.li < 65536) (hr : e.ri < 65536) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = pc+20 ∧ RegsPreserved [.x7] s t ∧
      MemEqOutside [(eb+24*j,eb+24*(j+1))] s t ∧ EntAt t eb j e ∧
      fld 32 t eb j = 0 ∧ fld 48 t eb j = 0 := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have step := symRun_reloc saveBlock rfl hc s hp (by
    simp only [Result.obligs,saveBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr]
    simp only [accessValid,rangeValid, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  let t := saveBlock.res.st.toState s (saveBlock.res.pc.eval s + (pc - 4096#64))
  have pack : (s.getReg .x24 ||| s.getReg .x25 <<< 16) =
      BitVec.ofNat 64 (2^16*e.ri+e.li) := by
    rw [l,r,BitVec.or_comm]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm,
      ← Nat.two_pow_add_eq_or_of_lt (by omega : e.li < 2^16)]
  let a := eb+24*j
  have mem (q : Word) : t.getMem q =
      if q = BitVec.ofNat 64 (a+16) then BitVec.ofNat 64 (2^16*e.ri+e.li)
      else if q = BitVec.ofNat 64 (a+8) then nodeLo1 e.v
      else if q = BitVec.ofNat 64 a then nodeLo0 e.v else s.getMem q := by
    simp only [t,SymState.toState_getMem,saveBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,
      ptr,bv_ofNat_add (eb+24*j) 8,bv_ofNat_add (eb+24*j) 16,lo,hi,a]
    rw [← pack,BitVec.add_zero]
    rfl
  have ne (x y : Nat) (h : x ≠ y) (hx : x ≤ 16) (hy : y ≤ 16) :
      ¬BitVec.ofNat 64 (a+x) = BitVec.ofNat 64 (a+y) := by
    unfold a
    rw [← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
    omega
  have last : lw t eb j = 2^16*e.ri+e.li := by
    unfold lw
    rw [mem,if_pos rfl,bv_ofNat_toNat_of_lt (by omega)]
  refine ⟨t,step,bv_reloc_pc0 pc 20,SymState.regsPreserved rfl s _,?_,
    ⟨⟨?_,?_,top⟩,by rw [last]; omega,hl,hr⟩,?_,?_⟩
  · intro q h
    have hh : q.toNat < eb+24*j ∨ eb+24*(j+1) ≤ q.toNat := h _ (List.mem_cons_self ..)
    rw [mem,if_neg,if_neg,if_neg] <;> rintro rfl <;> unfold a at hh <;>
      rw [bv_ofNat_toNat_of_lt (by omega)] at hh <;> omega
  · change t.getMem (BitVec.ofNat 64 (a+0)) = _
    rw [mem,if_neg (ne 0 16 (by decide) (by decide) (by decide)),
      if_neg (ne 0 8 (by decide) (by decide) (by decide)),Nat.add_zero,if_pos rfl]
  · rw [mem,if_neg (ne 8 16 (by decide) (by decide) (by decide)),if_pos rfl]
  · unfold fld; rw [last]; omega
  · unfold fld; rw [last]; omega

def stateAddr (i : Nat) := 0x40000 + 64*i

theorem ascend_run (hc : CodeAt im pc ascendCode) (s : MachineState) (hp : s.pc = pc)
    (i side : Nat) (hi : i < 2048) (hs : side < 2)
    (id : s.getReg .x8 = BitVec.ofNat 64 (2*i+side)) (base : s.getReg .x18 = 0x40000) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = pc+16 ∧ RegsPreserved [.x8,.x9,.x17] s t ∧
      (∀ q, t.getMem q = s.getMem q) ∧ t.getReg .x8 = BitVec.ofNat 64 i ∧
      t.getReg .x9 = BitVec.ofNat 64 (stateAddr i) ∧ t.getReg .x17 = BitVec.ofNat 64 side := by
  have sh : s.getReg .x8 >>> 1 = BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    simp only [id,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]
    omega
  refine ⟨_,symRun_reloc ascendBlock rfl hc s hp trivial,bv_reloc_pc0 pc 16,
    SymState.regsPreserved rfl s _,fun _ => rfl,sh,?_,?_⟩
  · change ((s.getReg .x8 >>> 1) <<< 6) + s.getReg .x18 = _
    rw [sh,base]
    apply BitVec.eq_of_toNat_eq
    simp [stateAddr,Nat.shiftLeft_eq]; omega
  · change s.getReg .x8 &&& 1#64 = _
    rw [id,show 1#64 = BitVec.ofNat 64 (2^1-1) by rfl]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by decide),
      Nat.and_two_pow_sub_one_eq_mod,bv_ofNat_toNat_of_lt (by omega)]
    omega

/-- Yukon K18 L2: the save as a property: `xp` more steps, x1 = `ra` (the K18 keygen's save ends in a
stub that returns through x1). -/
def SaveG (im : Image) (pc ra : Word) (xp : Nat) : Prop :=
  ∀ (s : MachineState), s.pc = pc → s.getReg .x1 = ra → ∀ (eb j : Nat), eb%8 = 0 →
    eb+24*(j+1) ≤ MEMORY_BYTES → ∀ (e : PEnt), s.getReg .x6 = BitVec.ofNat 64 (eb+24*j) →
    s.getReg .x13 = nodeLo0 e.v → s.getReg .x14 = nodeLo1 e.v → nodeHiBit e.v = 0 →
    s.getReg .x24 = BitVec.ofNat 64 e.li → s.getReg .x25 = BitVec.ofNat 64 e.ri →
    e.li < 65536 → e.ri < 65536 →
    ∃ t, Steps im s (5+xp) (5+xp) t ∧ t.pc = pc+20 ∧ RegsPreserved [.x7] s t ∧
      MemEqOutside [(eb+24*j,eb+24*(j+1))] s t ∧ EntAt t eb j e ∧
      fld 32 t eb j = 0 ∧ fld 48 t eb j = 0

theorem save_g (hc : CodeAt im pc saveCode) (ra : Word) : SaveG im pc ra 0 :=
  fun s hp _ eb j ea ez e ptr lo hi top l r hl hr => save_run hc s hp eb j ea ez e ptr lo hi top l r hl hr

def stageCode := countCode ++ saveCode ++ ascendCode

/-- Yukon K18 L2: `stage_run` with the save as a `SaveG`. -/
theorem stage_runG {ra : Word} {xp : Nat} (cc : CodeAt im pc countCode) (cs : SaveG im (pc+36) ra xp)
    (ca : CodeAt im (pc+56) ascendCode) (s : MachineState) (hp : s.pc = pc) (ra1 : s.getReg .x1 = ra)
    (i side eb j : Nat) (hi : i < 1024) (hs : side < 2)
    (ea : eb%8 = 0) (el : 0x700000 ≤ eb) (ez : eb+24*(j+1) ≤ MEMORY_BYTES)
    (id : s.getReg .x8 = BitVec.ofNat 64 (2*i+side)) (base : s.getReg .x18 = 0x40000)
    (e : PEnt) (low : s.getReg .x13 = nodeLo0 e.v) (high : s.getReg .x14 = nodeLo1 e.v)
    (top : nodeHiBit e.v = 0)
    (l : s.getReg .x24 = BitVec.ofNat 64 e.li) (r : s.getReg .x25 = BitVec.ofNat 64 e.ri)
    (hl : e.li < 65536) (hr : e.ri < 65536) (small : j < 65535) :
    let c := stateAddr (2*i+side)
    s.getReg .x9 = BitVec.ofNat 64 c → countAt s c = j →
    (extractWord32 (s.getMem (BitVec.ofNat 64 (c+8))) 0).toNat = eb →
    ∃ t, Steps im s (18+xp) (18+xp) t ∧ t.pc = pc+72 ∧
      RegsPreserved [.x6,.x7,.x8,.x9,.x15,.x16,.x17] s t ∧
      t.getReg .x8 = BitVec.ofNat 64 i ∧ t.getReg .x9 = BitVec.ofNat 64 (stateAddr i) ∧
      t.getReg .x17 = BitVec.ofNat 64 side ∧ t.getReg .x15 = BitVec.ofNat 64 (j+1) ∧
      t.getReg .x16 = BitVec.ofNat 64 eb ∧ countAt t c = j+1 ∧
      extractWord32 (t.getMem (BitVec.ofNat 64 (c+24))) 1 =
        extractWord32 (s.getMem (BitVec.ofNat 64 (c+24))) 1 ∧
      MemEqOutside [(c+24,c+32),(eb+24*j,eb+24*(j+1))] s t ∧
      EntAt t eb j e ∧ fld 32 t eb j = 0 ∧ fld 48 t eb j = 0 := by
  intro c reg cnt ptr
  have hm : MEMORY_BYTES = 2^24 := rfl
  have cz : c+64 ≤ 0x60000 := by unfold c stateAddr; omega
  obtain ⟨u,ru,pu,gu,u6,u15,u16,c1,h1,mu⟩ :=
    count_run cc s hp c eb j (by unfold c stateAddr; omega) cz reg cnt ptr small
  obtain ⟨v,rv,pv,gv,mv,ent,nx,z⟩ := cs u pu ((gu _ (by decide)).trans ra1) eb j ea ez e u6
    ((gu _ (by decide)).trans low) ((gu _ (by decide)).trans high) top
    ((gu _ (by decide)).trans l) ((gu _ (by decide)).trans r) hl hr
  have g : RegsPreserved [.x6,.x7,.x15,.x16] s v := gu.trans gv (by decide) (by decide)
  obtain ⟨t,rt,pt,gt,mt,t8,t9,t17⟩ := ascend_run ca v (by rw [pv,BitVec.add_assoc]; rfl)
    i side (by omega) hs ((g _ (by decide)).trans id) ((g _ (by decide)).trans base)
  have eq : t.getMem (BitVec.ofNat 64 (c+24)) = u.getMem (BitVec.ofNat 64 (c+24)) := by
    rw [mt]
    apply mv
    simp only [List.mem_singleton,forall_eq]
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  refine ⟨t,by rw [show 18+xp = 9+(5+xp)+4 by omega]; exact (ru.trans rv).trans rt,by rw [pt,BitVec.add_assoc]; rfl,
    g.trans gt (by decide) (by decide),t8,t9,t17,?_,?_,?_,by rw [eq,h1],?_,?_⟩
  · rw [gt _ (by decide),gv _ (by decide),u15]
  · rw [gt _ (by decide),gv _ (by decide),u16]
  · unfold countAt at c1 ⊢; rw [eq,c1]
  · intro q hq
    rw [mt,mv,mu]
    · exact fun a ha => hq a (by simp only [List.mem_singleton] at ha; simp [ha])
    · exact fun a ha => hq a (List.mem_cons_of_mem _ ha)
  · simp only [EntAt,Val,fld,lw,mt]
    exact ⟨ent,nx,z⟩

def putPairs (m st : Nat) (es ds : List PEnt) :=
  if st%2 = 0 then newP m es ds st else newP m ds es st

theorem finish_run (hc : CodeAt im pc readPublishCode) (s : MachineState) (hp : s.pc = pc)
    (a m b eb other st : Nat) (hm : 0 < m) (hu : m ≤ 2^20)
    (ba : b%8 = 0) (hi : b+8*m ≤ MEMORY_BYTES)
    (ea : eb%8 = 0) (lo : 0x700000 ≤ eb) (lo' : 0x700000 ≤ other)
    (row : RowAt s a m b) (base : s.getReg .x9 = BitVec.ofNat 64 a)
    (es ds : List PEnt) (e : PEnt) (len : es.length = st/2) (dl : ds.length = (st+1)/2)
    (be : eb+24*(es.length+1) ≤ b) (bo : other+24*ds.length ≤ b)
    (sep : eb+24*(es.length+1) ≤ other ∨ other+24*ds.length ≤ eb)
    (par : s.getReg .x17 = BitVec.ofNat 64 (st%2))
    (ptr : s.getReg .x16 = BitVec.ofNat 64 eb) (idx : s.getReg .x15 = BitVec.ofNat 64 (es.length+1))
    (small : es.length < 65535) (fresh : fld 32 s eb es.length = 0)
    (own : Queues s b m (st%2) eb es es.length)
    (opp : Queues s b m (1-st%2) other ds ds.length)
    (hv : InMerkle e.v ∨ m = 1) (low : s.getReg .x13 = nodeLo0 e.v)
    (high : s.getReg .x14 = nodeLo1 e.v) :
    ∃ t k, (k = 7 ∨ k = 13) ∧ Steps im s (17+k) (29+k) t ∧ t.pc = pc+124 ∧
      RegsPreserved [.x6,.x7,.x13,.x14,.x17,.x28,.x29] s t ∧
      MemEqOutside [(a+24,a+40),(eb,eb+24*es.length),(b,b+8*m)] s t ∧
      Queues t b m (st%2) eb (es++[e]) (es.length+1) ∧ Queues t b m (1-st%2) other ds ds.length ∧
      countAt t a = countAt s a ∧ Payload s t eb (es.length+1) ∧
      Pending t a (st%2) es.length other (putPairs m st (es++[e]) ds) := by
  let X := if st%2 = 0 then es++[e] else ds
  let Y := if st%2 = 0 then ds else es++[e]
  have x : (if st%2 = 0 then X else Y) = es++[e] := by by_cases h : st%2 = 0 <;> simp [X,Y,h]
  have y : (if st%2 = 0 then Y else X) = ds := by by_cases h : st%2 = 0 <;> simp [X,Y,h]
  have he : st/2 < if st%2 = 0 then X.length else Y.length := by
    rw [← apply_ite List.length, x,List.length_append]; simp [len]
  have r := read_publish_data hc s hp a m b eb other hm hu ba hi ea lo lo' row base X Y st
    X.length Y.length le_rfl le_rfl he par ptr (by rw [← len]; exact idx)
    (by omega) (by rw [← len]; exact fresh)
  have dn : (if st%2 = 0 then min (st/2) Y.length else min (st/2+1) X.length) = ds.length := by
    unfold X Y
    by_cases h : st%2 = 0 <;> simp [h] <;> omega
  have vn : ((es++[e]).getD es.length default).v = e.v := by
    simp [List.getD_eq_getElem?_getD]
  have dy : (if st%2 = 0 then Y.length else X.length) = ds.length := by
    rw [← apply_ite List.length,y]
  have pairs : newP m X Y st = putPairs m st (es++[e]) ds := by
    unfold X Y putPairs; split <;> rfl
  simp only [x,y,dy,dn,List.take_length,pairs] at r
  simp only [← len,vn] at r
  have own' : Queues s b m (st%2) eb (es++[e]) es.length := by
    intro z hz
    rw [inResidue_append le_rfl]
    exact own z hz
  obtain ⟨t,k,hk,step,pc',g,f,u,v,l,c,d,w⟩ := r be bo sep own' opp hv low high
  refine ⟨t,k,hk,step,pc',g,?_,u,v,congrArg BitVec.toNat c,d,by omega,w⟩
  have h := Nat.mod_lt e.v.toNat hm
  intro q hq
  apply f
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,slot] at hq ⊢
  omega

def record (tip : Bool) (j : Nat) (e : PEnt) : PEnt :=
  {e with li := if tip then j+1 else e.li+1, ri := if tip then 0 else e.ri+1}

def Saved (s : MachineState) (eb : Nat) (tip : Bool) (es : List PEnt) :=
  Entries s eb (es.mapIdx (record tip))

theorem Saved.extend {s t : MachineState} {eb : Nat} {tip : Bool} {es : List PEnt} {e : PEnt}
    (h : Saved s eb tip es) (g : Payload s t eb es.length)
    (ent : EntAt t eb es.length (record tip es.length e)) (z : fld 48 t eb es.length = 0) :
    Saved t eb tip (es++[e]) := by
  have he := g.entries (by simp) h
  unfold Saved
  rw [List.mapIdx_append]
  simp only [List.mapIdx_cons,List.mapIdx_nil,Nat.zero_add]
  constructor
  · intro j hj
    simp only [List.length_append,List.length_mapIdx,List.length_cons,List.length_nil] at hj
    by_cases hj' : j < es.length
    · have hlt : j < (es.mapIdx (record tip)).length := by simpa using hj'
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_left hlt]
      exact he.1 j hlt
    · have ej : j = es.length := by omega
      subst j
      simpa [List.getD_eq_getElem?_getD,List.getElem?_append_right] using ent
  · intro j hj
    simp only [List.length_append,List.length_mapIdx,List.length_cons,List.length_nil] at hj
    by_cases hj' : j < es.length
    · exact he.2 j (by simpa using hj')
    · rwa [show j = es.length by omega]

theorem Queues.stage {s t : MachineState} {eb b m side : Nat} {es : List PEnt}
    (q : Queues s b m side eb es es.length)
    (ba : b%8 = 0) (hi : b+8*m ≤ MEMORY_BYTES) (hs : side < 2)
    (be : eb+24*es.length ≤ b)
    (mem : ∀ a, (eb ≤ a ∧ a < eb+24*es.length) ∨ (b ≤ a ∧ a < b+8*m) →
      t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) :
    Queues t b m side eb es es.length := by
  intro x hx
  have hm : MEMORY_BYTES = 2^24 := rfl
  have keep (d : Nat) (hd : d ≤ 2) :
      t.getHalfword (BitVec.ofNat 64 (slot b x side+d)) =
      s.getHalfword (BitVec.ofNat 64 (slot b x side+d)) := by
    have eq : alignToDword (BitVec.ofNat 64 (slot b x side+d)) = BitVec.ofNat 64 (b+8*x) := by
      apply BitVec.eq_of_toNat_eq
      unfold slot
      rw [alignToDword_toNat,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
      omega
    rw [MachineState.getHalfword,MachineState.getHalfword,eq,mem _ (by omega)]
  refine ⟨(congrArg BitVec.toNat (keep 0 (by decide))).trans (q x hx).1,
    (congrArg BitVec.toNat (keep 2 (by decide))).trans (q x hx).2.1,Chain.congr ?_ (q x hx).2.2⟩
  intro i hi'
  have := List.mem_range.mp (List.mem_filter.mp hi').1
  unfold fld lw
  rw [mem _ (by omega)]

def putCode := stageCode ++ readPublishCode

structure PutInput (s : MachineState) (i st m b eb other : Nat) (tip : Bool)
    (es ds : List PEnt) (e : PEnt) : Prop where
  node : 1 ≤ i ∧ i < 1024
  mod : 0 < m ∧ m ≤ 2^20
  buckets : b%8 = 0 ∧ b+8*m ≤ MEMORY_BYTES
  slab : eb%8 = 0 ∧ 0x700000 ≤ eb ∧ eb+24*(es.length+1) ≤ b
  sib : 0x700000 ≤ other ∧ other+24*ds.length ≤ b
  sep : eb+24*(es.length+1) ≤ other ∨ other+24*ds.length ≤ eb
  len : es.length = st/2
  dl : ds.length = (st+1)/2
  small : es.length < 65535
  row : RowAt s (stateAddr i) m b
  id : s.getReg .x8 = BitVec.ofNat 64 (2*i+st%2)
  reg : s.getReg .x9 = BitVec.ofNat 64 (stateAddr (2*i+st%2))
  base : s.getReg .x18 = 0x40000
  cnt : countAt s (stateAddr (2*i+st%2)) = es.length
  ptr : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr (2*i+st%2)+8))) 0).toNat = eb
  saved : Saved s eb tip es
  own : Queues s b m (st%2) eb es es.length
  opp : Queues s b m (1-st%2) other ds ds.length
  valid : InMerkle e.v ∨ m = 1
  top : nodeHiBit e.v = 0
  low : s.getReg .x13 = nodeLo0 e.v
  high : s.getReg .x14 = nodeLo1 e.v
  left : s.getReg .x24 = BitVec.ofNat 64 (record tip es.length e).li
  right : s.getReg .x25 = BitVec.ofNat 64 (record tip es.length e).ri
  tags : (record tip es.length e).li < 65536 ∧ (record tip es.length e).ri < 65536

def PutS (im : Image) (pc : Word) : Prop :=
  ∀ (s : MachineState) (i st m b eb other : Nat) (tip : Bool) (es ds : List PEnt) (e : PEnt),
    s.pc = pc → PutInput s i st m b eb other tip es ds e →
    let a := stateAddr i
    let c := stateAddr (2*i+st%2)
    ∃ t k, (k = 7 ∨ k = 13) ∧ Steps im s (35+k) (47+k) t ∧ t.pc = pc+196 ∧
      RegsPreserved [.x6,.x7,.x8,.x9,.x13,.x14,.x15,.x16,.x17,.x28,.x29] s t ∧
      t.getReg .x8 = BitVec.ofNat 64 i ∧ t.getReg .x9 = BitVec.ofNat 64 a ∧
      countAt t c = es.length+1 ∧
      extractWord32 (t.getMem (BitVec.ofNat 64 (c+24))) 1 =
        extractWord32 (s.getMem (BitVec.ofNat 64 (c+24))) 1 ∧
      MemEqOutside [(c+24,c+32),(a+24,a+40),(eb,eb+24*(es.length+1)),(b,b+8*m)] s t ∧
      Saved t eb tip (es++[e]) ∧ Queues t b m (st%2) eb (es++[e]) (es.length+1) ∧
      Queues t b m (1-st%2) other ds ds.length ∧ countAt t a = countAt s a ∧
      Pending t a (st%2) es.length other (putPairs m st (es++[e]) ds)

/-- Yukon K18 L1: a put that may take `xp` more steps and needs x1 = `ra` (the K18 keygen's save
ends in a stub that returns with `jalr x0,0(x1)`). -/
def PutG (im : Image) (pc ra : Word) (xp : Nat) : Prop :=
  ∀ (s : MachineState) (i st m b eb other : Nat) (tip : Bool) (es ds : List PEnt) (e : PEnt),
    s.pc = pc → s.getReg .x1 = ra → PutInput s i st m b eb other tip es ds e →
    let a := stateAddr i
    let c := stateAddr (2*i+st%2)
    ∃ t k, (k = 7 ∨ k = 13) ∧ Steps im s (35+xp+k) (47+xp+k) t ∧ t.pc = pc+196 ∧
      RegsPreserved [.x6,.x7,.x8,.x9,.x13,.x14,.x15,.x16,.x17,.x28,.x29] s t ∧
      t.getReg .x8 = BitVec.ofNat 64 i ∧ t.getReg .x9 = BitVec.ofNat 64 a ∧
      countAt t c = es.length+1 ∧
      extractWord32 (t.getMem (BitVec.ofNat 64 (c+24))) 1 =
        extractWord32 (s.getMem (BitVec.ofNat 64 (c+24))) 1 ∧
      MemEqOutside [(c+24,c+32),(a+24,a+40),(eb,eb+24*(es.length+1)),(b,b+8*m)] s t ∧
      Saved t eb tip (es++[e]) ∧ Queues t b m (st%2) eb (es++[e]) (es.length+1) ∧
      Queues t b m (1-st%2) other ds ds.length ∧ countAt t a = countAt s a ∧
      Pending t a (st%2) es.length other (putPairs m st (es++[e]) ds)

theorem PutS.gen (h : PutS im pc) (ra : Word) : PutG im pc ra 0 :=
  fun s i st m b eb other tip es ds e hp _ inp => h s i st m b eb other tip es ds e hp inp

/-- Yukon K18 L2: the put from its count, save (`SaveG`), ascend and publish blocks. -/
theorem put_runG {ra : Word} {xp : Nat} (cc : CodeAt im pc countCode) (cs : SaveG im (pc+36) ra xp)
    (ca : CodeAt im (pc+56) ascendCode) (cf : CodeAt im (pc+72) readPublishCode) :
    PutG im pc ra xp := by
  intro s i st m b eb other tip es ds e hp ra1 h a c
  have hm : MEMORY_BYTES = 2^24 := rfl
  obtain ⟨il,ih⟩ := h.node
  obtain ⟨ea,el,be⟩ := h.slab
  obtain ⟨ba,bz⟩ := h.buckets
  obtain ⟨ol,bo⟩ := h.sib
  have sep := h.sep
  have ac : a+64 ≤ c := by unfold a c stateAddr; omega
  have cz : c+64 ≤ 0x60000 := by unfold c stateAddr; omega
  obtain ⟨u,ru,pu,gu,u8,u9,u17,u15,u16,cnt,sel,mu,ent,nx,z⟩ :=
    stage_runG cc cs ca s hp ra1 i (st%2) eb es.length ih (by omega) ea el (by omega) h.id h.base
      (record tip es.length e) h.low h.high h.top h.left h.right h.tags.1 h.tags.2 h.small
      h.reg h.cnt h.ptr
  have keep (d : Nat) (hd : d ≤ 48) :
      u.getMem (BitVec.ofNat 64 (a+d)) = s.getMem (BitVec.ofNat 64 (a+d)) := by
    apply mu
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  have row : RowAt u a m b :=
    ⟨h.row.align,h.row.bound,by rw [show u.getMem (BitVec.ofNat 64 a) = _ from keep 0 (by decide)]; exact h.row.modulus,
      by rw [keep 8 (by decide)]; exact h.row.buckets,
      by rw [keep 48 (by decide)]; exact h.row.radix⟩
  have same (q : Nat) (hq : (eb ≤ q ∧ q < eb+24*es.length) ∨
      (other ≤ q ∧ q < other+24*ds.length) ∨ (b ≤ q ∧ q < b+8*m)) :
      u.getMem (BitVec.ofNat 64 q) = s.getMem (BitVec.ofNat 64 q) := by
    apply mu
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  have old : Payload s u eb es.length := payload_of_mem fun q h1 h2 => same q (Or.inl ⟨h1,h2⟩)
  have own := h.own.stage (t := u) ba bz (by omega) (by omega) (fun q hq => same q (by tauto))
  have opp := h.opp.stage (t := u) ba bz (by omega) bo (fun q hq => same q (Or.inr hq))
  obtain ⟨t,k,hk,rt,pt,gt,mt,qo,qd,ct,data,wait⟩ :=
    finish_run cf u pu a m b eb other st h.mod.1 h.mod.2 ba bz ea el ol row u9 es ds e
      h.len h.dl be bo sep u17 u16 u15 h.small nx own opp h.valid
      ((gu _ (by decide)).trans h.low) ((gu _ (by decide)).trans h.high)
  have eq : t.getMem (BitVec.ofNat 64 (c+24)) = u.getMem (BitVec.ofNat 64 (c+24)) := by
    apply mt
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  refine ⟨t,k,hk,?_,by rw [pt,BitVec.add_assoc]; rfl,gu.trans gt (by decide) (by decide),
    (gt _ (by decide)).trans u8,(gt _ (by decide)).trans u9,?_,by rw [eq,sel],?_,?_,
    qo,qd,?_,wait⟩
  · rw [show 35+xp+k = 18+xp+(17+k) by omega,show 47+xp+k = 18+xp+(29+k) by omega]
    exact ru.trans rt
  · unfold countAt at cnt ⊢
    rw [eq,cnt]
  · intro q hq
    rw [mt,mu]
    all_goals
      simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at hq ⊢
      omega
  · exact data.entries (by simp) (h.saved.extend old ent z)
  · rw [ct]
    unfold countAt
    rw [keep _ (by decide)]

/-- Yukon K18 L2: kept name. -/
theorem put_run (hc : CodeAt im pc putCode) : PutS im pc := by
  have cs : CodeAt im pc stageCode := by
    have h' := CodeAt.sub hc 0 18 (by decide)
    rwa [show pc + BitVec.ofNat 64 (4 * 0) = pc from BitVec.add_zero pc] at h'
  have cf : CodeAt im (pc+72) readPublishCode := CodeAt.sub hc 18 31 (by decide)
  have cc : CodeAt im pc countCode := by
    have h := CodeAt.sub cs 0 9 (by decide)
    rwa [show pc + BitVec.ofNat 64 (4 * 0) = pc from BitVec.add_zero pc] at h
  have sv : CodeAt im (pc+36) saveCode := CodeAt.sub cs 9 5 (by decide)
  have ca : CodeAt im (pc+56) ascendCode := CodeAt.sub cs 14 4 (by decide)
  intro s i st m b eb other tip es ds e hp h
  exact put_runG cc (save_g sv (s.getReg .x1)) ca cf s i st m b eb other tip es ds e hp rfl h

open ShrincsGolfCandidate.S2795.Machine.MemPreds

structure Plan where
  entry : Nat → Nat
  bucket : Nat → Nat
  capacity : Nat → Nat
  modulus : Nat → Nat

structure WalkPlan extends Plan where
  layer : Fin 4
  tree : Nat

instance : Coe WalkPlan Plan := ⟨WalkPlan.toPlan⟩

def Plan.top (d : Plan) : WalkPlan := ⟨d, 3, 0⟩
def WalkPlan.width (d : WalkPlan) := htN d.layer
def WalkPlan.limit (d : WalkPlan) := if d.layer.val = 3 then 0xdad2a0 else 0xb80000
def WalkPlan.rowEnd (d : WalkPlan) := if d.layer.val = 3 then 0x50000 else 0x60000

theorem WalkPlan.bounds (d : WalkPlan) :
    412 ≤ d.width ∧ d.width ≤ 992 ∧ d.limit ≤ 0xdad2a0 ∧
    0x40000 + 128*d.width ≤ d.rowEnd ∧ d.rowEnd ≤ 0x60000 := by
  obtain ⟨p,⟨l,hl⟩,tree⟩ := d
  change 412 ≤ htN l ∧ htN l ≤ 992 ∧ (if l = 3 then 0xdad2a0 else 0xb80000 : Nat) ≤ 0xdad2a0 ∧
    0x40000 + 128*htN l ≤ (if l = 3 then 0x50000 else 0x60000 : Nat) ∧
    (if l = 3 then 0x50000 else 0x60000 : Nat) ≤ 0x60000
  interval_cases l <;> decide

def WalkPlan.Valid (d : WalkPlan) : Prop :=
  (∀ i, 2 ≤ i → i < 2*d.width → d.entry i%8 = 0 ∧ 0x700000 ≤ d.entry i ∧
    0 < d.capacity i ∧ d.capacity i < 65535 ∧
    d.entry i + 24*d.capacity i ≤ (if i = (2*d.width-1) then d.bucket 1 else d.entry (i+1))) ∧
  (∀ i, 1 ≤ i → i < d.width → d.bucket i%8 = 0 ∧ 0 < d.modulus i ∧ d.modulus i ≤ 2^20 ∧
    d.bucket i + 8*d.modulus i ≤ (if i = (d.width-1) then d.limit else d.bucket (i+1)))

def Rows (d : WalkPlan) (s : MachineState) (ends : List (List Node)) :
    Tr → Nat → Nat → Nat → Prop
  | .tip n, i, k, x =>
    let lf := leafAtIdx d.layer k x
    d.width ≤ i ∧ i < 2*d.width ∧ d.capacity i = n ∧ lf < d.width ∧
    s.getMem (BitVec.ofNat 64 (stateAddr i+16)) = BitVec.ofNat 64 (256+d.layer.val*4096+lf*65536) ∧
    s.getMem (BitVec.ofNat 64 (stateAddr i+40)) = BitVec.ofNat 64 (0xd4000+72*lf) ∧
    (ends.getD lf []).length = 3 ∧ ∀ j < 3, NodeAt s (BitVec.ofNat 64 (0xd4000+72*lf+24*j))
      ((ends.getD lf []).getD j 0)
  | .join m n l r, i, k, x =>
    1 ≤ i ∧ i < d.width ∧ d.capacity i = n ∧ d.modulus i = m ∧
    RowAt s (stateAddr i) m (d.bucket i) ∧
    s.getMem (BitVec.ofNat 64 (stateAddr i+40)) = 0 ∧
    (i ≠ 1 → s.getMem (BitVec.ofNat 64 (stateAddr i+16)) =
      BitVec.ofNat 64 (512+d.layer.val*4096+x*65536+(k-1)*2^28)) ∧
    Rows d s ends l (2*i) (k-1) (2*x) ∧ Rows d s ends r (2*i+1) (k-1) (2*x+1)

def WalkPlan.Descriptors (d : WalkPlan) (s : MachineState) (ends : List (List Node)) : Prop :=
  Rows d s ends (htShape d.layer) 1 (htHeight d.layer) 0 ∧ ∀ i, 2 ≤ i → i < 2*d.width →
    (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr i))) 0).toNat = d.capacity i ∧
    (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr i+8))) 0).toNat = d.entry i

abbrev Plan.Valid (d : Plan) := d.top.Valid
abbrev Descriptors (d : Plan) := d.top.Descriptors

def Cursor (d : Plan) (s : MachineState) (i st : Nat) (q : List (Nat × Nat)) : Prop :=
  Pending s (stateAddr i) ((st+1)%2) ((st-1)/2) (d.entry (2*i+st%2)) q

def Children (d : Plan) (s : MachineState) (i m : Nat) (l r : PSt) : Prop :=
  Queues s (d.bucket i) m 0 (d.entry (2*i)) l.es l.es.length ∧
  Queues s (d.bucket i) m 1 (d.entry (2*i+1)) r.es r.es.length

def TreeAt (d : Plan) (s : MachineState) : Tr → Nat → PSt → Prop
  | .tip _, i, .tip es => countAt s (stateAddr i) = es.length ∧ Saved s (d.entry i) true es
  | .join m _ tl tr, i, .join es l r st q =>
    countAt s (stateAddr i) = es.length ∧ Saved s (d.entry i) false es ∧
    Cursor d s i st q ∧ Children d s i m l r ∧
    TreeAt d s tl (2*i) l ∧ TreeAt d s tr (2*i+1) r
  | _, _, _ => False

structure WalkAt (image : Image) (put pop : Word) : Prop where
  counts : CodeAt image put putCode
  links : CodeAt image pop popCode

theorem WalkAt.put {put pop : Word} (h : WalkAt im put pop) : PutS im put :=
  put_run h.counts

def WalkPlan.clearEnd (d : WalkPlan) := d.bucket (d.width-1) + 8*d.modulus (d.width-1)

theorem WalkPlan.clear_le {d : WalkPlan} (h : d.Valid) : d.clearEnd ≤ d.limit := by
  have bounds := d.bounds
  simpa [clearEnd] using (h.2 (d.width-1) (by omega) (by omega)).2.2.2

theorem WalkPlan.bucket_end {d : WalkPlan} (h : d.Valid) {i : Nat} (il : 1 ≤ i) (ih : i < d.width) :
    d.bucket 1 ≤ d.bucket i ∧ d.bucket i+8*d.modulus i ≤ d.clearEnd := by
  have bounds := d.bounds
  have step (j : Nat) (jl : 1 ≤ j) (jh : j < (d.width-1)) :
      d.bucket j+8*d.modulus j ≤ d.bucket (j+1) := by
    simpa [show j ≠ (d.width-1) by omega] using (h.2 j jl (by omega)).2.2.2
  have mono {x y : Nat} (hx : 1 ≤ x) (le : x ≤ y) (hy : y ≤ (d.width-1)) : d.bucket x ≤ d.bucket y := by
    induction y, le using Nat.le_induction with
    | base => exact le_rfl
    | succ y le ih => exact le_trans (ih (by omega)) (le_trans (Nat.le_add_right ..)
        (step y (by omega) (by omega)))
  refine ⟨mono le_rfl il (by omega),?_⟩
  unfold clearEnd
  by_cases e : i = d.width-1
  · rw [e]
  exact le_trans (step i il (by omega))
    (le_trans (mono (by omega) (by omega) le_rfl) (Nat.le_add_right ..))

theorem WalkPlan.bucket_room {d : WalkPlan} (h : d.Valid) {i : Nat} (il : 1 ≤ i) (ih : i < d.width) :
    d.bucket 1 ≤ d.bucket i ∧ d.bucket i+8*d.modulus i ≤ d.limit :=
  let b := WalkPlan.bucket_end h il ih
  ⟨b.1,le_trans b.2 (WalkPlan.clear_le h)⟩

theorem WalkPlan.init_tree {d : WalkPlan} {s : MachineState} {ends : List (List Node)}
    (h : d.Valid)
    (zero : ∀ i, 1 ≤ i → i < 2*d.width → s.getMem (BitVec.ofNat 64 (stateAddr i+24)) = 0 ∧
      s.getMem (BitVec.ofNat 64 (stateAddr i+32)) = 0)
    (clear : ∀ j < (d.clearEnd - d.bucket 1)/8,
      s.getMem (BitVec.ofNat 64 (d.bucket 1+8*j)) = 0)
    {t : Tr} {i k x : Nat} (rows : Rows d s ends t i k x) : TreeAt d s t i (PSt.init t) := by
  have bounds := d.bounds
  have empty (eb : Nat) (tip : Bool) : Saved s eb tip [] := by
    simp [Saved,Entries,EntsAt]
  induction t generalizing i k x with
  | tip n =>
    obtain ⟨il,ih,_⟩ := rows
    exact ⟨by rw [countAt,(zero i (by omega) ih).1]; rfl,empty _ _⟩
  | join m n l r hl hr =>
    obtain ⟨il,ih,_,hm,_,_,_,rl,rr⟩ := rows
    obtain ⟨z,w⟩ := zero i il (by omega)
    have ba := (h.2 i il ih).1
    have a1 := (h.2 1 le_rfl (by omega)).1
    have upper := WalkPlan.clear_le h
    obtain ⟨le,hi⟩ := WalkPlan.bucket_end h il ih
    rw [hm] at hi
    have mem : MEMORY_BYTES = 2^24 := rfl
    have q (side eb : Nat) (hs : side < 2) : Queues s (d.bucket i) m side eb [] 0 :=
      clear_queues le (by omega) a1 ba (by omega) clear side eb hs []
    refine ⟨by rw [countAt,z]; rfl,empty _ _,?_,?_,hl rl,hr rr⟩
    · exact ⟨by rw [z]; rfl,[],by rw [w]; rfl,True.intro,rfl⟩
    · unfold Children
      rw [Z.init_es,Z.init_es]
      exact ⟨q 0 _ (by decide),q 1 _ (by decide)⟩

theorem WalkPlan.entry_room {d : WalkPlan} (h : d.Valid) {i : Nat} (il : 2 ≤ i) (ih : i < 2*d.width) :
    d.entry i+24*d.capacity i ≤ d.bucket 1 := by
  have bounds := d.bounds
  have step (j : Nat) (jl : 2 ≤ j) (jh : j < (2*d.width-1)) :
      d.entry j + 24*d.capacity j ≤ d.entry (j+1) := by
    simpa [show j ≠ (2*d.width-1) by omega] using (h.1 j jl (by omega)).2.2.2.2
  have last : d.entry (2*d.width-1) + 24*d.capacity (2*d.width-1) ≤ d.bucket 1 := by
    simpa using (h.1 (2*d.width-1) (by omega) (by omega)).2.2.2.2
  by_cases eq : i = (2*d.width-1)
  · exact eq.symm ▸ last
  have mono {x y : Nat} (hx : 2 ≤ x) (le : x ≤ y) (hy : y ≤ (2*d.width-1)) : d.entry x ≤ d.entry y := by
    induction y, le using Nat.le_induction with
    | base => exact le_rfl
    | succ y le ih => exact le_trans (ih (by omega)) (le_trans (Nat.le_add_right ..)
        (step y (by omega) (by omega)))
  have a := step i il (by omega)
  have f := mono (x := i+1) (y := (2*d.width-1)) (by omega) (by omega) le_rfl
  omega

theorem pending_cursor {s : MachineState} {d : Plan} {i st : Nat} {q : List (Nat × Nat)}
    (h : Pending s (stateAddr i) (st%2) (st/2) (d.entry (2*i+(1-st%2))) q) :
    Cursor d s i (st+1) q := by
  unfold Cursor
  rwa [show (st+1+1)%2 = st%2 by omega,show (st+1-1)/2 = st/2 by omega,
    show (st+1)%2 = 1-st%2 by omega]

/-- Yukon K18 L1: `WalkAt.pop` for any pop with `PopW`. -/
theorem pop_cursor {pop : Word} (pw : PopW im pop)
    {d : WalkPlan} (h : d.Valid) {i st : Nat} (il : 1 ≤ i) (ih : i < d.width)
    (s : MachineState) (hp : s.pc = pop) (base : s.getReg .x9 = BitVec.ofNat 64 (stateAddr i))
    {p : Nat × Nat} {q : List (Nat × Nat)} (cur : Cursor d s i st (p::q))
    {tip : Bool} {ds : List PEnt} :
    let child := 2*i+st%2
    let idx := if st%2 = 1 then p.2 else p.1
    Saved s (d.entry child) tip ds → ds.length ≤ d.capacity child → idx < ds.length →
    s.getReg .x29 = BitVec.ofNat 64 (d.entry child+24*idx) →
    ∃ t, Steps im s 2 2 t ∧ t.pc = pop+8 ∧ RegsPreserved [.x29] s t ∧
      MemEqOutside [(stateAddr i+32,stateAddr i+40)] s t ∧ Cursor d t i st q := by
  have bounds := d.bounds
  intro child idx saved le lt ptr
  have hm : MEMORY_BYTES = 2^24 := rfl
  have cl : 2 ≤ child := by unfold child; omega
  have ch : child < 2*d.width := by unfold child; omega
  have a := h.1 child cl ch
  have b := WalkPlan.entry_room h cl ch
  have z := (WalkPlan.bucket_room h il ih).2
  have y := (WalkPlan.bucket_room h il ih).1
  exact pw s hp (stateAddr i) (d.entry child) ((st+1)%2) ((st-1)/2) (by unfold stateAddr; omega) (by unfold stateAddr; omega)
    a.1 a.2.1 (ds.mapIdx (record tip)) (by rw [List.length_mapIdx]; omega) p q saved cur base
    idx (by unfold idx; split <;> split <;> first | rfl | omega) (by rw [List.length_mapIdx]; exact lt) ptr

theorem WalkPlan.put_input {d : WalkPlan} (h : d.Valid)
    {i st : Nat} (il : 1 ≤ i) (ih : i < d.width) {s : MachineState}
    {ends : List (List Node)} (hd : WalkPlan.Descriptors d s ends)
    (row : RowAt s (stateAddr i) (d.modulus i) (d.bucket i))
    {tip : Bool} {es ds : List PEnt} {e : PEnt}
    (len : es.length = st/2) (dl : ds.length = (st+1)/2)
    (base : s.getReg .x18 = 0x40000)
    (valid : InMerkle e.v) (top : nodeHiBit e.v = 0)
    (low : s.getReg .x13 = nodeLo0 e.v) (high : s.getReg .x14 = nodeLo1 e.v)
    (left : s.getReg .x24 = BitVec.ofNat 64 (record tip es.length e).li)
    (right : s.getReg .x25 = BitVec.ofNat 64 (record tip es.length e).ri)
    (tags : (record tip es.length e).li < 65536 ∧ (record tip es.length e).ri < 65536) :
    let j := 2*i+st%2
    let k := 2*i+(1-st%2)
    es.length < d.capacity j → ds.length ≤ d.capacity k →
    s.getReg .x8 = BitVec.ofNat 64 j → s.getReg .x9 = BitVec.ofNat 64 (stateAddr j) →
    countAt s (stateAddr j) = es.length → Saved s (d.entry j) tip es →
    Queues s (d.bucket i) (d.modulus i) (st%2) (d.entry j) es es.length →
    Queues s (d.bucket i) (d.modulus i) (1-st%2) (d.entry k) ds ds.length →
    PutInput s i st (d.modulus i) (d.bucket i) (d.entry j) (d.entry k) tip es ds e := by
  have bounds := d.bounds
  intro j k je kd id reg cnt save own opp
  have hm : MEMORY_BYTES = 2^24 := rfl
  have jl : 2 ≤ j := by unfold j; omega
  have jh : j < 2*d.width := by unfold j; omega
  have kl : 2 ≤ k := by unfold k; omega
  have kh : k < 2*d.width := by unfold k; omega
  obtain ⟨ba,ml,mh,_⟩ := h.2 i il ih
  obtain ⟨ja,lo,_,cap,_⟩ := h.1 j jl jh
  obtain ⟨b,z⟩ := WalkPlan.bucket_room h il ih
  have y := WalkPlan.entry_room h jl jh
  have x := WalkPlan.entry_room h kl kh
  refine ⟨⟨il,by omega⟩,⟨ml,mh⟩,⟨ba,by omega⟩,⟨ja,lo,by omega⟩,
    ⟨(h.1 k kl kh).2.1,by omega⟩,?_,len,dl,by omega,row,id,reg,base,cnt,
    (hd.2 j jl jh).2,save,own,opp,Or.inl valid,top,low,high,left,right,tags⟩
  have adj : j+1 = k ∨ k+1 = j := by unfold j k; omega
  rcases adj with a|a
  · have step := (h.1 j jl jh).2.2.2.2
    rw [if_neg (by omega),a] at step
    exact Or.inl (by omega)
  · have step := (h.1 k kl kh).2.2.2.2
    rw [if_neg (by omega),a] at step
    exact Or.inr (by omega)

open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Scheme (hQuery)

def lookCode : List (BitVec 32) := [
  0x0204e303#32, 0x08031e63#32]

def downCode : List (BitVec 32) := [
  0x01c4e303#32, 0x00141413#32, 0x00640433#32, 0x00641493#32, 0x012484b3#32]

def gateCode : List (BitVec 32) := [
  0x0184e303#32, 0x0004e383#32, 0x20737e63#32]

/-- Yukon XO: the walk's gate, its full-node branch re-encoded (the walk is a word shorter);
`gateCode` stays for the FTS signer's queue at 0x2d7c. -/
def gateCodeW : List (BitVec 32) := [
  0x0184e303#32, 0x0004e383#32, 0x20737c63#32]

def kindCode : List (BitVec 32) := [
  0x0284b383#32, 0xfc038ae3#32]

def leafCode : List (BitVec 32) := [
  0x0104be03#32, 0x02131e93#32, 0x01de6e33#32, 0x00130c13#32, 0x00000c93#32,
  0x0003be83#32, 0x0083bf03#32, 0x01db3823#32, 0x01eb3c23#32, 0x0103be83#32,
  0x028e9e93#32, 0x01de6e33#32, 0x0183be83#32, 0x0203bf03#32, 0x03db3023#32,
  0x03eb3423#32, 0x0283be83#32, 0x029e9e93#32, 0x01de6e33#32, 0x0303be83#32,
  0x0383bf03#32, 0x03db3823#32, 0x03eb3c23#32, 0x0403be83#32, 0x02ae9e93#32,
  0x01de6e33#32, 0x01cb3023#32, 0x0a40006f#32]

def selectCode : List (BitVec 32) := [
  0x00741393#32, 0x012383b3#32, 0x01c4ee03#32, 0x000e0863#32]

def leftCode : List (BitVec 32) := [
  0x0183ec03#32, 0x00030c93#32, 0x00c0006f#32]

def rightCode : List (BitVec 32) := [
  0x00030c13#32, 0x0583ec83#32]

def ptrCode : List (BitVec 32) := [
  0x0083ee83#32, 0x0483ef03#32, 0x001c1f93#32, 0x018f8fb3#32, 0x003f9f93#32,
  0x01fe86b3#32, 0xfe868693#32, 0x001c9f93#32, 0x019f8fb3#32, 0x003f9f93#32,
  0x01ff0733#32, 0xfe870713#32, 0x00068e93#32, 0x000e0463#32]

def flipCode : List (BitVec 32) := [
  0x00070e93#32]

def packetCode : List (BitVec 32) := [
  0x0104be83#32, 0x01db3023#32, 0x0006b303#32, 0x0086b383#32, 0x00073e03#32,
  0x00873e83#32, 0x006b3823#32, 0x007b3c23#32, 0x03cb3023#32, 0x03db3423#32,
  0x020b3823#32, 0x020b3c23#32, 0x00100313#32, 0x10640663#32]

/-- Yukon XO: the walk's packet; its exit branch (`beq x8,x6`) lands 4 bytes nearer, the walk being a word
shorter. `packetCode` stays for the schedule's and the batch's copies. -/
def packetCodeW : List (BitVec 32) := [
  0x0104be83#32, 0x01db3023#32, 0x0006b303#32, 0x0086b383#32, 0x00073e03#32,
  0x00873e83#32, 0x006b3823#32, 0x007b3c23#32, 0x03cb3023#32, 0x03db3423#32,
  0x020b3823#32, 0x020b3c23#32, 0x00100313#32, 0x10640463#32]

def askCode : List (BitVec 32) := [
  0x000b0513#32, 0x04000593#32, 0x040b0613#32, 0x00000293#32]

def ecallCode : List (BitVec 32) := [
  0x00000073#32]

def reduceCode : List (BitVec 32) := [
  0x00063683#32, 0x00863703#32, 0x01063303#32, 0x03737333#32, 0x00871713#32,
  0x00875713#32, 0x03831313#32, 0x00e36733#32]

def loopCode : List (BitVec 32) := [
  0xdc9ff06f#32]

/-- Yukon R-p1: the walk without its loop-back word. The keygen copy keeps the word (`walkCode`); the
signer's word 142 jumps to the sp dispatcher at 0x2b40 (`LoopBack`). -/
def walkBody := lookCode ++ downCode ++ gateCodeW ++ kindCode ++ leafCode ++
  selectCode ++ leftCode ++ rightCode ++ ptrCode ++ flipCode ++ popCode ++
  packetCodeW ++ askCode ++ ecallCode ++ reduceCode ++ putCode

def walkCode := walkBody ++ loopCode

theorem walkBody_length : walkBody.length = 142 := rfl

theorem walk_at (hc : CodeAt im pc walkBody) : WalkAt im (pc+372) (pc+256) :=
  ⟨CodeAt.sub hc 93 49 (by decide), CodeAt.sub hc 64 2 (by decide)⟩

shrincs_block lookBlock := symRun {} lookCode 0x1000#64 2
shrincs_block downBlock := symRun {} downCode 0x1000#64 5
shrincs_block gateBlock := symRun {} gateCode 0x1000#64 3
shrincs_block gateBlockW := symRun {} gateCodeW 0x1000#64 3
shrincs_block kindBlock := symRun {} kindCode 0x1000#64 2
shrincs_block loopBlock := symRun {} loopCode 0x1000#64 1

structure Here (s : MachineState) (i : Nat) : Prop where
  id : s.getReg .x8 = BitVec.ofNat 64 i
  row : s.getReg .x9 = BitVec.ofNat 64 (stateAddr i)
  base : s.getReg .x18 = 0x40000

def headAt (s : MachineState) (i : Nat) :=
  (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr i+32))) 0).toNat

theorem Cursor.head {s : MachineState} {d : Plan} {i st : Nat} {q : List (Nat × Nat)}
    (h : Cursor d s i st q) :
    (headAt s i = 0 ↔ q = []) ∧
    ∀ p ps, q = p::ps → (if st%2 = 1 then p.2 else p.1) + 1 = headAt s i ∧
      (if st%2 = 1 then p.1 else p.2) = (st-1)/2 := by
  obtain ⟨_,xs,hx,_,rfl⟩ := h
  unfold headAt
  rw [hx]
  cases xs with
  | nil => simp [hd1,partners]
  | cons j xs =>
    simp only [hd1,partners,List.map_cons]
    rcases Nat.mod_two_eq_zero_or_one st with e|e <;>
      simp [e, show (st+1)%2 = 1-st%2 by omega]

theorem loop_run (hc : CodeAt im pc walkCode) (s : MachineState) (hp : s.pc = pc+568) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = pc ∧ RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have c : CodeAt im (pc+568) loopCode := CodeAt.sub hc 142 1 (by decide)
  refine ⟨_,symRun_reloc loopBlock rfl c s hp trivial,?_,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  change 3528#64 + (pc + 568 - 4096#64) = pc
  exact (bv_reloc_off pc 568 3528 0 rfl).trans (BitVec.add_zero _)

/-- Yukon R-p1: the walk's way back from word 142 to its start, for every sp of a walk (at least 0xf91000;
the F grid runs at 0xf90000). At most 4 steps; only x6 changes. -/
def LoopBack (im : Image) (pc : Word) : Prop :=
  ∀ s : MachineState, s.pc = pc+568 → 0xf91000 ≤ (s.getReg .x2).toNat →
    ∃ t n, n ≤ 4 ∧ Steps im s n n t ∧ t.pc = pc ∧ RegsPreserved [.x6] s t ∧ ∀ a, t.getMem a = s.getMem a

/-- Yukon R-p1: the signer's word 142 at 0x3414 (`j 0x2b40`) and the dispatcher at 0x2b40
(`lui x6,0xf91; bltu x2,x6,0x2d7c; j 0x31dc`). -/
def hopCode : List (BitVec 32) := [0xf2cff06f#32]
def dispCode : List (BitVec 32) := [0x00f91337#32,0x22616c63#32,0x6940006f#32]

shrincs_block hopB := symRun {} hopCode 0x3414#64 1
shrincs_block dispTest := symRun {} (dispCode.take 2) 0x2b40#64 2
shrincs_block dispBack := symRun {} (dispCode.drop 2) 0x2b48#64 1

theorem hop_run {s : MachineState} (hc : CodeAt im 0x3414 hopCode) (hp : s.pc = 0x3414) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = 0x2b40 ∧ RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_,symRun_sound hopB hc s hp trivial,rfl,SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩

theorem disp_test {s : MachineState} (hc : CodeAt im 0x2b40 dispCode) (hp : s.pc = 0x2b40) :
    ∃ t, Steps im s 2 2 t ∧
      t.pc = (if (s.getReg .x2).ult 0xf91000#64 then 0x2d7c else 0x2b48) ∧
      RegsPreserved [.x6] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have c : CodeAt im 0x2b40 (dispCode.take 2) := by simpa using CodeAt.sub hc 0 2 (by decide)
  refine ⟨_,symRun_sound dispTest c s hp trivial,?_,SymState.regsPreserved rfl s _,
    SymState.memEq_of_nil rfl s _⟩
  rw [Result.toState,SymState.toState_pc]
  change (if (s.getReg .x2).ult 0xf91000#64 then 11644#64 else 11080#64) = _
  by_cases h : (s.getReg .x2).ult 0xf91000#64 = true
  · rw [if_pos h,if_pos h]; rfl
  · rw [if_neg h,if_neg h]; rfl

theorem loop_back_disp (hop : CodeAt im 0x3414 hopCode) (disp : CodeAt im 0x2b40 dispCode) :
    LoopBack im 0x31dc := by
  intro s hp sp
  obtain ⟨u,ru,pu,gu,mu⟩ := hop_run hop (s := s) (by rw [hp]; rfl)
  obtain ⟨v,rv,pv,gv,mv⟩ := disp_test disp pu
  have nl : ¬ (u.getReg .x2).ult 0xf91000#64 = true := by
    rw [gu _ (by simp)]; simp [BitVec.ult]; omega
  rw [if_neg nl] at pv
  have c : CodeAt im 0x2b48 (dispCode.drop 2) := CodeAt.sub disp 2 1 (by decide)
  have rw' := symRun_sound dispBack c v pv trivial
  refine ⟨_,4,le_rfl,(ru.trans rv).trans rw',rfl,?_,?_⟩
  · have gw : RegsPreserved [] v (dispBack.res.toState v) := SymState.regsPreserved rfl v _
    exact fun r hr => (gw r (by simp)).trans ((gv r hr).trans (gu r (by simp)))
  · exact fun a => ((SymState.memEq_of_nil rfl v _) a).trans ((mv a).trans (mu a))

theorem disp_grid {s : MachineState} (hop : CodeAt im 0x3414 hopCode) (disp : CodeAt im 0x2b40 dispCode)
    (hp : s.pc = 0x3414) (sp : (s.getReg .x2).toNat < 0xf91000) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = 0x2d7c ∧ RegsPreserved [.x6] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨u,ru,pu,gu,mu⟩ := hop_run hop hp
  obtain ⟨v,rv,pv,gv,mv⟩ := disp_test disp pu
  have lt : (u.getReg .x2).ult 0xf91000#64 = true := by
    rw [gu _ (by simp)]; simp [BitVec.ult]; omega
  rw [if_pos lt] at pv
  exact ⟨v,ru.trans rv,pv,fun r hr => (gv r hr).trans (gu r (by simp)),fun a => (mv a).trans (mu a)⟩

/-- Yukon K18 L1: the queue blocks with the pop as any `P` (`QueueBlocks`: the `lwu` pop's code). -/
structure QueueBlocksP (im : Image) (pc : Word) (G : List (BitVec 32)) (P : Prop) : Prop where
  look : CodeAt im pc lookCode
  down : CodeAt im (pc+8) downCode
  gate : CodeAt im (pc+28) G
  select : CodeAt im (pc+160) selectCode
  left : CodeAt im (pc+176) leftCode
  right : CodeAt im (pc+188) rightCode
  ptr : CodeAt im (pc+196) ptrCode
  flip : CodeAt im (pc+252) flipCode
  pop : P

abbrev QueueBlocks (im : Image) (pc : Word) := QueueBlocksP im pc gateCode (CodeAt im (pc+256) popCode)

variable {P : Prop} {G : List (BitVec 32)}

theorem walk_queue (hc : CodeAt im pc walkBody) : QueueBlocksP im pc gateCodeW (CodeAt im (pc+256) popCode) := by
  refine ⟨?_, CodeAt.sub hc 2 5 (by decide), CodeAt.sub hc 7 3 (by decide),
    CodeAt.sub hc 40 4 (by decide), CodeAt.sub hc 44 3 (by decide),
    CodeAt.sub hc 47 2 (by decide), CodeAt.sub hc 49 14 (by decide),
    CodeAt.sub hc 63 1 (by decide), CodeAt.sub hc 64 2 (by decide)⟩
  have z := CodeAt.sub hc 0 2 (by decide)
  rwa [show pc + BitVec.ofNat 64 (4 * 0) = pc from BitVec.add_zero pc] at z

def Packet (s : MachineState) (q : Query) : Prop :=
  ∃ w, q = mkQuery 1 le_rfl w ∧
    ∀ j < 8, s.getMem (0x1000#64 + BitVec.ofNat 64 (8*j)) = w j

def PairG (im : Image) (pc pktPC : Word) : Prop :=
  ∀ (s : MachineState), s.pc = pc+160 →
    ∀ {d : WalkPlan} {ends : List (List Node)}, d.Valid → WalkPlan.Descriptors d s ends →
    ∀ {i st : Nat} {p : Nat × Nat} {q : List (Nat × Nat)} {l r : PSt} {tl tr : Bool},
      1 ≤ i → i < d.width → Here s i → Cursor d s i st (p::q) →
      (s.getReg .x6).toNat = headAt s i →
      countAt s (stateAddr (2*i)) = (st+1)/2 → countAt s (stateAddr (2*i+1)) = st/2 →
      l.es.length = (st+1)/2 → r.es.length = st/2 →
      Saved s (d.entry (2*i)) tl l.es → Saved s (d.entry (2*i+1)) tr r.es →
      l.es.length ≤ d.capacity (2*i) → r.es.length ≤ d.capacity (2*i+1) →
      p.1 < l.es.length ∧ p.2 < r.es.length →
      ∃ t k, k ≤ 27 ∧ Steps im s k k t ∧ t.pc = pktPC ∧
        t.getReg .x24 = BitVec.ofNat 64 (p.1+1) ∧ t.getReg .x25 = BitVec.ofNat 64 (p.2+1) ∧
        t.getReg .x13 = BitVec.ofNat 64 (d.entry (2*i)+24*p.1) ∧
        t.getReg .x14 = BitVec.ofNat 64 (d.entry (2*i+1)+24*p.2) ∧
        RegsPreserved [.x5,.x7,.x13,.x14,.x24,.x25,.x28,.x29,.x30,.x31] s t ∧
        MemEqOutside [(stateAddr i+32,stateAddr i+40)] s t ∧ Cursor d t i st q

def PktG (im : Image) (pc pktPC hashPC : Word) : Prop :=
  ∀ (s : MachineState), s.pc = pktPC →
    ∀ {i x y layer treeId : Nat}, i < 1024 → Here s i → s.getReg .x22 = 0x1000#64 →
      s.getReg .x13 = BitVec.ofNat 64 x → s.getReg .x14 = BitVec.ofNat 64 y →
      x%8 = 0 → 0x700000 ≤ x → x+16 ≤ MEMORY_BYTES →
      y%8 = 0 → 0x700000 ≤ y → y+16 ≤ MEMORY_BYTES →
      s.getMem 0x1008 = BitVec.ofNat 64 treeId →
      ∀ {v w : Node}, Val s x v → Val s y w →
      ∀ {k j : Nat}, (i ≠ 1 → s.getMem (BitVec.ofNat 64 (stateAddr i+16)) =
        packHdr0 0 KIND_H_HT layer j (k-1) 0 0) →
      ∃ t n, n ≤ 16 ∧ Steps im s n n t ∧ t.pc = (if i = 1 then pc+580 else hashPC) ∧
        RegsPreserved [.x5,.x6,.x7,.x28,.x29] s t ∧
        MemEqOutside [(0x1000,0x1008),(0x1010,0x1040)] s t ∧
        (i ≠ 1 → Packet t (wireHN layer treeId j (k-1) 0 v w))

def LeafG (im : Image) (pc hashPC : Word) : Prop :=
  ∀ (s : MachineState), s.pc = pc+48 →
    ∀ {i lf n treeId : Nat} {layer : Fin 4}, i < 2048 → lf < 1024 → n < 128 →
      Here s i → s.getReg .x22 = 0x1000#64 →
      s.getMem 0x1008 = BitVec.ofNat 64 treeId →
      s.getReg .x6 = BitVec.ofNat 64 n →
      s.getReg .x7 = BitVec.ofNat 64 (0xd4000+72*lf) →
      s.getMem (BitVec.ofNat 64 (stateAddr i+16)) = Z.leafHdr layer lf →
      ∀ (a b c : Node), NodeAt s (s.getReg .x7) a →
        NodeAt s (s.getReg .x7+24#64) b → NodeAt s (s.getReg .x7+48#64) c →
      ∃ t, Steps im s 28 28 t ∧ t.pc = hashPC ∧
        t.getReg .x24 = BitVec.ofNat 64 (n+1) ∧ t.getReg .x25 = 0 ∧
        RegsPreserved [.x24,.x25,.x28,.x29,.x30] s t ∧
        MemEqOutside [(0x1000,0x1008),(0x1010,0x1040)] s t ∧
        Packet t (Fold.wireFoldLeaf layer treeId lf n [a,b,c])

def HashG (im : Image) (hashPC exitPC : Word) : Prop :=
  ∀ (s : MachineState), s.pc = hashPC →
    s.getReg .x22 = 0x1000 → s.getReg .x23 = 135 → ∀ {q : Query}, Packet s q →
    Amt im s (hQuery q) 18 fun t a _ calls =>
      calls = 1 ∧ t.pc = exitPC ∧ t.getReg .x13 = nodeLo0 (merkleNodeOf a) ∧
      t.getReg .x14 = nodeLo1 (merkleNodeOf a) ∧
      RegsPreserved [.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14] s t ∧
      MemEqOutside [(0x1040,0x1060)] s t

/-- Yukon K18 L1 + P6a: the walk's blocks with pair/leaf/packet/hash/put as semantic properties. -/
structure WalkW (im : Image) (pc ra : Word) (xp : Nat) : Prop where
  look : CodeAt im pc lookCode
  down : CodeAt im (pc+8) downCode
  gate : CodeAt im (pc+28) gateCodeW
  kind : CodeAt im (pc+40) kindCode
  core : ∃ pktPC hashPC : Word, PairG im pc pktPC ∧ LeafG im pc hashPC ∧
    PktG im pc pktPC hashPC ∧ HashG im hashPC (pc+372)
  put : PutG im (pc+372) ra xp
  small : xp ≤ 7

variable {ra : Word} {xp : Nat}

theorem look_at (c : CodeAt im pc lookCode) (s : MachineState) (hp : s.pc = pc)
    {d : Plan} {i st : Nat} {q : List (Nat × Nat)}
    (hi : i < 1024) (node : Here s i) (cur : Cursor d s i st q) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if q = [] then pc+8 else pc+160) ∧
      (t.getReg .x6).toNat = headAt s i ∧ RegsPreserved [.x6] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have step := symRun_reloc lookBlock rfl c s hp (by
    simp only [Result.obligs,lookBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,node.row,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let v := (extractWord32 (s.getMem (s.getReg .x9 + 32#64)) 0).zeroExtend 64
  have val : v.toNat = headAt s i := by
    unfold v headAt
    rw [node.row,bv_ofNat_add (stateAddr i) 32]
    simp; omega
  refine ⟨_,step,?_,val,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if v != 0#64 then 4256#64 else 4104#64) + (pc - 4096#64) = _
  have eq : v = 0#64 ↔ q = [] := by rw [← BitVec.toNat_inj,val]; exact cur.head.1
  by_cases z : v = 0#64
  · simpa [z,eq.mp z] using bv_reloc_pc0 pc 8
  · simpa [z,mt eq.mpr z] using bv_reloc_pc0 pc 160

theorem look_core (hc : QueueBlocksP im pc G P) (s : MachineState) (hp : s.pc = pc)
    {d : Plan} {i st : Nat} {q : List (Nat × Nat)}
    (hi : i < 1024) (node : Here s i) (cur : Cursor d s i st q) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if q = [] then pc+8 else pc+160) ∧
      (t.getReg .x6).toNat = headAt s i ∧ RegsPreserved [.x6] s t ∧
      ∀ a, t.getMem a = s.getMem a :=
  look_at hc.look s hp hi node cur

theorem look_run (hc : WalkW im pc ra xp) (s : MachineState) (hp : s.pc = pc)
    {d : Plan} {i st : Nat} {q : List (Nat × Nat)}
    (hi : i < 1024) (node : Here s i) (cur : Cursor d s i st q) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if q = [] then pc+8 else pc+160) ∧
      (t.getReg .x6).toNat = headAt s i ∧ RegsPreserved [.x6] s t ∧
      ∀ a, t.getMem a = s.getMem a :=
  look_at hc.look s hp hi node cur

theorem down_at (c : CodeAt im (pc+8) downCode) (s : MachineState) (hp : s.pc = pc+8)
    {i st : Nat} (hi : i < 1024) (node : Here s i)
    (sel : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr i+24))) 1).toNat = st%2) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = pc+28 ∧ Here t (2*i+st%2) ∧
      RegsPreserved [.x6,.x8,.x9] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have step := symRun_reloc downBlock rfl c s hp (by
    simp only [Result.obligs,downBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,node.row,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let v := (extractWord32 (s.getMem (s.getReg .x9 + 24#64)) 1).zeroExtend 64
  have val : v.toNat = st%2 := by
    unfold v
    rw [node.row,bv_ofNat_add (stateAddr i) 24,← sel]
    simp; omega
  have id : (s.getReg .x8 <<< 1) + v = BitVec.ofNat 64 (2*i+st%2) := by
    apply BitVec.eq_of_toNat_eq
    simp only [node.id,BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,val,Nat.shiftLeft_eq]
    omega
  refine ⟨_,step,bv_reloc_off pc 8 4116 28 rfl,⟨id,?_,node.base⟩,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  change (((s.getReg .x8 <<< 1) + v) <<< 6) + s.getReg .x18 = _
  rw [id,node.base]
  apply BitVec.eq_of_toNat_eq
  simp [stateAddr,Nat.shiftLeft_eq]; omega

theorem down_core (hc : QueueBlocksP im pc G P) (s : MachineState) (hp : s.pc = pc+8)
    {i st : Nat} (hi : i < 1024) (node : Here s i)
    (sel : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr i+24))) 1).toNat = st%2) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = pc+28 ∧ Here t (2*i+st%2) ∧
      RegsPreserved [.x6,.x8,.x9] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  down_at hc.down s hp hi node sel

theorem down_run (hc : WalkW im pc ra xp) (s : MachineState) (hp : s.pc = pc+8)
    {i st : Nat} (hi : i < 1024) (node : Here s i)
    (sel : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr i+24))) 1).toNat = st%2) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = pc+28 ∧ Here t (2*i+st%2) ∧
      RegsPreserved [.x6,.x8,.x9] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  down_at hc.down s hp hi node sel

theorem gate_at (c : CodeAt im (pc+28) gateCode) (s : MachineState) (hp : s.pc = pc+28)
    {i n cap : Nat} (hi : i < 2048) (node : Here s i)
    (cnt : countAt s (stateAddr i) = n)
    (limit : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr i))) 0).toNat = cap) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = (if n < cap then pc+40 else pc+576) ∧
      t.getReg .x6 = BitVec.ofNat 64 n ∧ RegsPreserved [.x6,.x7] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have step := symRun_reloc gateBlock rfl c s hp (by
    simp only [Result.obligs,gateBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,node.row,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let v := (extractWord32 (s.getMem (s.getReg .x9 + 24#64)) 0).zeroExtend 64
  let w := (extractWord32 (s.getMem (s.getReg .x9)) 0).zeroExtend 64
  have vn : v.toNat = n := by
    unfold v
    rw [node.row,bv_ofNat_add (stateAddr i) 24,← cnt,countAt]
    simp; omega
  have wc : w.toNat = cap := by
    unfold w
    rw [node.row,← limit]
    simp; omega
  refine ⟨_,step,?_,show v = _ by rw [← vn]; simp,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if !v.ult w then 4644#64 else 4108#64) + (pc + 28 - 4096#64) = _
  simp only [show (!v.ult w) = true ↔ ¬ n < cap by simp [BitVec.ult,vn,wc]]
  by_cases e : n < cap
  · simpa only [e,not_true_eq_false,ite_true,ite_false] using bv_reloc_off pc 28 4108#64 40 rfl
  · simpa only [e,not_false_eq_true,ite_true,ite_false] using bv_reloc_off pc 28 4644#64 576 rfl

theorem gate_core (hc : QueueBlocksP im pc gateCode P) (s : MachineState) (hp : s.pc = pc+28)
    {i n cap : Nat} (hi : i < 2048) (node : Here s i)
    (cnt : countAt s (stateAddr i) = n)
    (limit : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr i))) 0).toNat = cap) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = (if n < cap then pc+40 else pc+576) ∧
      t.getReg .x6 = BitVec.ofNat 64 n ∧ RegsPreserved [.x6,.x7] s t ∧
      ∀ a, t.getMem a = s.getMem a :=
  gate_at hc.gate s hp hi node cnt limit

/-- Yukon XO: the walk's gate (`gateCodeW`): a full node goes 4 bytes nearer, to the walk's word 143. -/
theorem gate_atW (c : CodeAt im (pc+28) gateCodeW) (s : MachineState) (hp : s.pc = pc+28)
    {i n cap : Nat} (hi : i < 2048) (node : Here s i)
    (cnt : countAt s (stateAddr i) = n)
    (limit : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr i))) 0).toNat = cap) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = (if n < cap then pc+40 else pc+572) ∧
      t.getReg .x6 = BitVec.ofNat 64 n ∧ RegsPreserved [.x6,.x7] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have step := symRun_reloc gateBlockW rfl c s hp (by
    simp only [Result.obligs,gateBlockW.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,node.row,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let v := (extractWord32 (s.getMem (s.getReg .x9 + 24#64)) 0).zeroExtend 64
  let w := (extractWord32 (s.getMem (s.getReg .x9)) 0).zeroExtend 64
  have vn : v.toNat = n := by
    unfold v
    rw [node.row,bv_ofNat_add (stateAddr i) 24,← cnt,countAt]
    simp; omega
  have wc : w.toNat = cap := by
    unfold w
    rw [node.row,← limit]
    simp; omega
  refine ⟨_,step,?_,show v = _ by rw [← vn]; simp,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if !v.ult w then 4640#64 else 4108#64) + (pc + 28 - 4096#64) = _
  simp only [show (!v.ult w) = true ↔ ¬ n < cap by simp [BitVec.ult,vn,wc]]
  by_cases e : n < cap
  · simpa only [e,not_true_eq_false,ite_true,ite_false] using bv_reloc_off pc 28 4108#64 40 rfl
  · simpa only [e,not_false_eq_true,ite_true,ite_false] using bv_reloc_off pc 28 4640#64 572 rfl

theorem gate_coreW (hc : QueueBlocksP im pc gateCodeW P) (s : MachineState) (hp : s.pc = pc+28)
    {i n cap : Nat} (hi : i < 2048) (node : Here s i)
    (cnt : countAt s (stateAddr i) = n)
    (limit : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr i))) 0).toNat = cap) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = (if n < cap then pc+40 else pc+572) ∧
      t.getReg .x6 = BitVec.ofNat 64 n ∧ RegsPreserved [.x6,.x7] s t ∧
      ∀ a, t.getMem a = s.getMem a :=
  gate_atW hc.gate s hp hi node cnt limit

theorem gate_run (hc : WalkW im pc ra xp) (s : MachineState) (hp : s.pc = pc+28)
    {i n cap : Nat} (hi : i < 2048) (node : Here s i)
    (cnt : countAt s (stateAddr i) = n)
    (limit : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr i))) 0).toNat = cap) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = (if n < cap then pc+40 else pc+572) ∧
      t.getReg .x6 = BitVec.ofNat 64 n ∧ RegsPreserved [.x6,.x7] s t ∧
      ∀ a, t.getMem a = s.getMem a :=
  gate_atW hc.gate s hp hi node cnt limit

theorem kind_run (hc : WalkW im pc ra xp) (s : MachineState) (hp : s.pc = pc+40)
    {i : Nat} (hi : i < 2048) (node : Here s i) :
    let ptr := s.getMem (BitVec.ofNat 64 (stateAddr i+40))
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if ptr = 0 then pc else pc+48) ∧
      t.getReg .x7 = ptr ∧ RegsPreserved [.x7] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  intro ptr
  have c : CodeAt im (pc+40) kindCode := hc.kind
  have step := symRun_reloc kindBlock rfl c s hp (by
    simp only [Result.obligs,kindBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,node.row,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  have val : s.getMem (s.getReg .x9 + 40#64) = ptr := by
    rw [node.row,bv_ofNat_add (stateAddr i) 40]
  refine ⟨_,step,?_,val,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if s.getMem (s.getReg .x9 + 40#64) == 0#64 then 4056#64 else 4104#64) +
    (pc + 40 - 4096#64) = _
  by_cases z : ptr = 0#64
  · simpa [val,z] using (bv_reloc_off pc 40 4056 0 rfl).trans (BitVec.add_zero _)
  · simpa [val,z] using bv_reloc_off pc 40 4104 48 rfl

theorem Here.keep {s t : MachineState} {i : Nat} {rs : List Reg}
    (h : Here s i) (g : RegsPreserved rs s t)
    (e : Reg.x8 ∉ rs ∧ Reg.x9 ∉ rs ∧ Reg.x18 ∉ rs) : Here t i :=
  ⟨(g _ e.1).trans h.id,(g _ e.2.1).trans h.row,(g _ e.2.2).trans h.base⟩

theorem dispatch_run (hc : WalkW im pc ra xp) (s : MachineState) (hp : s.pc = pc)
    {d : WalkPlan} {ends : List (List Node)} (hd : WalkPlan.Descriptors d s ends)
    {i st : Nat} {q : List (Nat × Nat)}
    (lo : 1 ≤ i) (hi : i < d.width) (node : Here s i) (cur : Cursor d s i st q) :
    let j := 2*i+st%2
    let n := countAt s (stateAddr j)
    let ptr := s.getMem (BitVec.ofNat 64 (stateAddr j+40))
    ∃ t, Steps im s (if q ≠ [] then 2 else if n < d.capacity j then 12 else 10)
      (if q ≠ [] then 2 else if n < d.capacity j then 12 else 10) t ∧
      RegsPreserved [.x6,.x7,.x8,.x9] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      if q ≠ [] then t.pc = pc+160 ∧ Here t i ∧ (t.getReg .x6).toNat = headAt s i
      else Here t j ∧ (if n < d.capacity j then
        t.pc = (if ptr = 0 then pc else pc+48) ∧ t.getReg .x6 = BitVec.ofNat 64 n ∧
        t.getReg .x7 = ptr else t.pc = pc+572) := by
  have bounds := d.bounds
  intro j n ptr
  obtain ⟨u,ru,pu,hu,gu,mu⟩ := look_run hc s hp (by omega) node cur
  by_cases e : q = []
  · simp only [e,ne_eq,not_true_eq_false,ite_false,ite_true] at pu ⊢
    have jh : j < 2*d.width := by unfold j; omega
    obtain ⟨v,rv,pv,hv,gv,mv⟩ := down_run hc u pu (st := st) (by omega) (node.keep gu (by decide)) (by
      rw [mu,cur.1]; omega)
    have mem (a : Word) : v.getMem a = s.getMem a := (mv a).trans (mu a)
    obtain ⟨w,rw',pw,cw,gw,mw⟩ := gate_run hc v pv (n := n) (cap := d.capacity j) (by omega) hv
      (by unfold n countAt; rw [mem]) (by rw [mem]; exact (hd.2 j (by unfold j; omega) jh).1)
    have reg : RegsPreserved [.x6,.x7,.x8,.x9] s w :=
      (gu.trans gv (by decide) (by decide) : RegsPreserved [.x6,.x8,.x9] s v).trans gw
        (by decide) (by decide)
    have hw := hv.keep gw (by decide)
    by_cases ok : n < d.capacity j
    · rw [if_pos ok] at pw
      obtain ⟨t,rt,pt,ct,gt,mt⟩ := kind_run hc w pw (by omega) hw
      rw [mw,mem] at pt ct
      simp only [if_pos ok]
      exact ⟨t,((ru.trans rv).trans rw').trans rt,reg.trans gt (by decide) (by decide),
        fun a => (mt a).trans ((mw a).trans (mem a)),hw.keep gt (by decide),pt,
        (gt _ (by decide)).trans cw,ct⟩
    · simp only [if_neg ok] at pw ⊢
      exact ⟨w,(ru.trans rv).trans rw',reg,fun a => (mw a).trans (mem a),hw,pw⟩
  · rw [if_neg e] at pu
    simp only [if_pos e]
    exact ⟨u,ru,gu.mono (by decide),mu,pu,node.keep gu (by decide),hu⟩

shrincs_block selectBlock := symRun {} selectCode 0x1000#64 4
shrincs_block leftBlock := symRun {} leftCode 0x1000#64 3
shrincs_block rightBlock := symRun {} rightCode 0x1000#64 2

theorem select_core (hc : QueueBlocksP im pc G P) (s : MachineState) (hp : s.pc = pc+160)
    {i st : Nat} (hi : i < 1024) (node : Here s i)
    (sel : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr i+24))) 1).toNat = st%2) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = (if st%2 = 0 then pc+188 else pc+176) ∧
      t.getReg .x7 = BitVec.ofNat 64 (stateAddr (2*i)) ∧ (t.getReg .x28).toNat = st%2 ∧
      RegsPreserved [.x7,.x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have c := hc.select
  have step := symRun_reloc selectBlock rfl c s hp (by
    simp only [Result.obligs,selectBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,node.row,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let v := (extractWord32 (s.getMem (s.getReg .x9 + 24#64)) 1).zeroExtend 64
  have val : v.toNat = st%2 := by
    unfold v
    rw [node.row,bv_ofNat_add (stateAddr i) 24,← sel]
    simp; omega
  refine ⟨_,step,?_,?_,val,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · rw [SymState.toState_pc]
    change (if v == 0#64 then 4124#64 else 4112#64) + (pc + 160 - 4096#64) = _
    have eq : v = 0#64 ↔ st%2 = 0 := by rw [← BitVec.toNat_inj,val]; rfl
    by_cases z : v = 0#64
    · simpa [z,eq.mp z] using bv_reloc_off pc 160 4124 188 rfl
    · simpa [z,mt eq.mpr z] using bv_reloc_off pc 160 4112 176 rfl
  · change (s.getReg .x8 <<< 7) + s.getReg .x18 = _
    rw [node.id,node.base]
    apply BitVec.eq_of_toNat_eq
    simp [stateAddr,Nat.shiftLeft_eq]; omega

theorem refs_core (hc : QueueBlocksP im pc G P) (s : MachineState) (hp : s.pc = pc+160)
    {d : Plan} {i st : Nat} {p : Nat × Nat} {q : List (Nat × Nat)}
    (hi : i < 1024) (node : Here s i) (cur : Cursor d s i st (p::q))
    (head : (s.getReg .x6).toNat = headAt s i)
    (cl : countAt s (stateAddr (2*i)) = (st+1)/2)
    (cr : countAt s (stateAddr (2*i+1)) = st/2)
    (lt : p.1 < (st+1)/2 ∧ p.2 < st/2) :
    ∃ t k, (k = 6 ∨ k = 7) ∧ Steps im s k k t ∧ t.pc = pc+196 ∧
      t.getReg .x7 = BitVec.ofNat 64 (stateAddr (2*i)) ∧ (t.getReg .x28).toNat = st%2 ∧
      t.getReg .x24 = BitVec.ofNat 64 (p.1+1) ∧ t.getReg .x25 = BitVec.ofNat 64 (p.2+1) ∧
      RegsPreserved [.x7,.x28,.x24,.x25] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨u,ru,pu,base,v,gu,mu⟩ := select_core hc s hp (st := st) hi node (by rw [cur.1]; omega)
  obtain ⟨opp,own⟩ := cur.head.2 _ _ rfl
  have num : u.getReg .x6 = BitVec.ofNat 64 (headAt s i) := by
    rw [gu _ (by decide),← head]; simp
  rcases Nat.mod_two_eq_zero_or_one st with e|e
  · rw [if_pos e] at pu
    simp only [e, Nat.zero_ne_one,ite_false] at opp own
    have c := hc.right
    have step := symRun_reloc rightBlock rfl c u pu (by
      simp only [Result.obligs,rightBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base,
        stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
        BitVec.toNat_add,BitVec.toNat_ofNat]
      omega)
    have g := SymState.regsPreserved (st := rightBlock.res.st) (clob := [.x24,.x25]) rfl u
      (rightBlock.res.pc.eval u + (pc + 188 - 4096#64))
    refine ⟨_,6,Or.inl rfl,ru.trans step,bv_reloc_off pc 188 4104 196 rfl,base,v,
      by rw [opp]; exact num,?_,gu.trans g (by decide) (by decide),mu⟩
    change (extractWord32 (u.getMem (u.getReg .x7 + 88#64)) 0).zeroExtend 64 = _
    rw [base,mu,bv_ofNat_add (stateAddr (2*i)) 88,
      show stateAddr (2*i)+88 = stateAddr (2*i+1)+24 by unfold stateAddr; omega,
      show p.2+1 = st/2 by omega,← cr,countAt]
    apply BitVec.eq_of_toNat_eq
    simp
  · rw [if_neg (by omega)] at pu
    simp only [e,ite_true] at opp own
    have c := hc.left
    have step := symRun_reloc leftBlock rfl c u pu (by
      simp only [Result.obligs,leftBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base,
        stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
        BitVec.toNat_add,BitVec.toNat_ofNat]
      omega)
    have g := SymState.regsPreserved (st := leftBlock.res.st) (clob := [.x24,.x25]) rfl u
      (leftBlock.res.pc.eval u + (pc + 176 - 4096#64))
    refine ⟨_,7,Or.inr rfl,ru.trans step,bv_reloc_off pc 176 4116 196 rfl,base,v,
      ?_,by rw [opp]; exact num,gu.trans g (by decide) (by decide),mu⟩
    change (extractWord32 (u.getMem (u.getReg .x7 + 24#64)) 0).zeroExtend 64 = _
    rw [base,mu,bv_ofNat_add (stateAddr (2*i)) 24,show p.1+1 = (st+1)/2 by omega,← cl,countAt]
    apply BitVec.eq_of_toNat_eq
    simp

shrincs_block ptrBlock := symRun {} ptrCode 0x1000#64 14
shrincs_block flipBlock := symRun {} flipCode 0x1000#64 1

private theorem ref_addr (base : Word) (eb j : Nat) (h : base.toNat = eb) :
    base + (((BitVec.ofNat 64 (j+1) <<< 1) + BitVec.ofNat 64 (j+1)) <<< 3) +
      18446744073709551592#64 = BitVec.ofNat 64 (eb+24*j) := by
  rw [show base = BitVec.ofNat 64 eb by rw [← h]; simp,t24,bv_ofNat_add,
    show eb+24*(j+1) = eb+24*j+24 by omega,← bv_ofNat_add,BitVec.add_assoc]
  exact BitVec.add_zero _

theorem ptr_core (hc : QueueBlocksP im pc G P) (s : MachineState) (hp : s.pc = pc+196)
    {d : Plan} {i st : Nat} {p : Nat × Nat} (hi : i < 1024)
    (base : s.getReg .x7 = BitVec.ofNat 64 (stateAddr (2*i))) (side : (s.getReg .x28).toNat = st%2)
    (left : s.getReg .x24 = BitVec.ofNat 64 (p.1+1)) (right : s.getReg .x25 = BitVec.ofNat 64 (p.2+1))
    (bl : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr (2*i)+8))) 0).toNat = d.entry (2*i))
    (br : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr (2*i+1)+8))) 0).toNat = d.entry (2*i+1)) :
    let l := BitVec.ofNat 64 (d.entry (2*i)+24*p.1)
    let r := BitVec.ofNat 64 (d.entry (2*i+1)+24*p.2)
    ∃ t k, (k = 14 ∨ k = 15) ∧ Steps im s k k t ∧ t.pc = pc+256 ∧
      t.getReg .x13 = l ∧ t.getReg .x14 = r ∧ t.getReg .x29 = (if st%2 = 1 then r else l) ∧
      RegsPreserved [.x13,.x14,.x29,.x30,.x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  intro l r
  have c := hc.ptr
  have step := symRun_reloc ptrBlock rfl c s hp (by
    simp only [Result.obligs,ptrBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let u := ptrBlock.res.st.toState s (ptrBlock.res.pc.eval s + (pc+196-4096#64))
  have g : RegsPreserved [.x13,.x14,.x29,.x30,.x31] s u := SymState.regsPreserved rfl s _
  have ul : u.getReg .x13 = l := by
    simp only [u,SymState.toState_getReg,ptrBlock.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,
      LoadKind.fromWord,base,left,bv_ofNat_add (stateAddr (2*i)) 8]
    apply ref_addr
    rw [← bl]; simp; omega
  have ur : u.getReg .x14 = r := by
    simp only [u,SymState.toState_getReg,ptrBlock.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,
      LoadKind.fromWord,base,right,bv_ofNat_add (stateAddr (2*i)) 72,
      show stateAddr (2*i)+72 = stateAddr (2*i+1)+8 by unfold stateAddr; omega]
    apply ref_addr
    rw [← br]; simp; omega
  have up : u.pc = if st%2 = 0 then pc+256 else pc+252 := by
    change (if s.getReg .x28 == 0#64 then 4156#64 else 4152#64) + (pc+196-4096#64) = _
    have eq : s.getReg .x28 = 0#64 ↔ st%2 = 0 := by rw [← BitVec.toNat_inj,side]; rfl
    by_cases z : s.getReg .x28 = 0#64
    · simpa [z,eq.mp z] using bv_reloc_off pc 196 4156 256 rfl
    · simpa [z,mt eq.mpr z] using bv_reloc_off pc 196 4152 252 rfl
  rcases Nat.mod_two_eq_zero_or_one st with e|e
  · rw [if_pos e] at up
    exact ⟨u,14,Or.inl rfl,step,up,ul,ur,by rw [if_neg (by omega)]; exact ul,g,fun _ => rfl⟩
  · rw [if_neg (by omega)] at up
    have f := hc.flip
    have z := symRun_reloc flipBlock rfl f u up trivial
    have gt := SymState.regsPreserved (st := flipBlock.res.st) (clob := [.x29]) rfl u
      (flipBlock.res.pc.eval u + (pc+252-4096#64))
    exact ⟨_,15,Or.inr rfl,step.trans z,bv_reloc_off pc 252 4100 256 rfl,ul,ur,
      by rw [if_pos e]; exact ur,g.trans gt (by decide) (by decide),fun _ => rfl⟩

theorem Saved.val {s : MachineState} {eb : Nat} {tip : Bool} {st : PSt} {j : Nat}
    (saved : Saved s eb tip st.es) (lt : j < st.es.length) :
    Val s (eb+24*j) (st.at' j) := by
  have a := (saved.1 j (by simpa using lt)).1
  simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,lt,record,PSt.at'] using a

theorem Cursor.same {s t : MachineState} {d : Plan} {i st : Nat} {q : List (Nat × Nat)}
    (h : Cursor d s i st q) (m : ∀ a, t.getMem a = s.getMem a) : Cursor d t i st q := by
  obtain ⟨sel,xs,hd,ch,eq⟩ := h
  exact ⟨by rw [m,sel],xs,by rw [m,hd],Chain.congr (fun _ _ => by unfold fld lw; rw [m]) ch,eq⟩

theorem Saved.same {s t : MachineState} {eb : Nat} {tip : Bool} {es : List PEnt}
    (h : Saved s eb tip es) (m : ∀ a, t.getMem a = s.getMem a) : Saved t eb tip es :=
  ⟨EntsAt.congr (fun _ _ _ => m _) h.1,fun j hj => by
    have := h.2 j hj; unfold fld lw at this ⊢; rw [m,this]⟩

theorem pair_g_inline (hc : QueueBlocksP im pc G (PopW im (pc+256))) : PairG im pc (pc+264) := by
  intro s hp d ends h hd i st p q l r tl tr il ih node cur head cl cr ll lr sl sr bl br lt
  have bounds := d.bounds
  obtain ⟨u,a,ha,ru,pu,base,v,x,y,gu,mu⟩ := refs_core hc s hp (by omega) node cur head cl cr (by omega)
  obtain ⟨w,b,hb,rw',pw,z,w',ptr,gw,mw⟩ := ptr_core hc u pu (d := d) (p := p) (by omega) base v x y
    (by rw [mu]; exact (hd.2 _ (by omega) (by omega)).2)
    (by rw [mu]; exact (hd.2 _ (by omega) (by omega)).2)
  have mem (a : Word) : w.getMem a = s.getMem a := (mw a).trans (mu a)
  have hw := (node.keep gu (by decide)).keep gw (by decide)
  have pop : ∃ t, Steps im w 2 2 t ∧ t.pc = pc+256+8 ∧ RegsPreserved [.x29] w t ∧
      MemEqOutside [(stateAddr i+32,stateAddr i+40)] w t ∧ Cursor d t i st q := by
    rcases Nat.mod_two_eq_zero_or_one st with e|e
    · apply pop_cursor hc.pop h il ih w pw hw.row (cur.same mem) (tip := tl) (ds := l.es)
      all_goals simp only [e,Nat.add_zero,Nat.zero_ne_one,ite_false] at ptr ⊢
      exacts [sl.same mem,bl,lt.1,ptr]
    · apply pop_cursor hc.pop h il ih w pw hw.row (cur.same mem) (tip := tr) (ds := r.es)
      all_goals simp only [e,ite_true] at ptr ⊢
      exacts [sr.same mem,br,lt.2,ptr]
  obtain ⟨t,rt,pt,gt,mt,ct⟩ := pop
  refine ⟨t,_,by show a+b+2 ≤ 27; omega,(ru.trans rw').trans rt,
    by rw [pt,BitVec.add_assoc]; rfl,?_,?_,(gt _ (by decide)).trans z,
    (gt _ (by decide)).trans w',?_,fun a ha => (mt a ha).trans (mem a),ct⟩
  · rw [gt _ (by decide),gw _ (by decide),x]
  · rw [gt _ (by decide),gw _ (by decide),y]
  · exact (((gu.trans gw (by decide) (by decide) :
      RegsPreserved [.x7,.x13,.x14,.x24,.x25,.x28,.x29,.x30,.x31] s w).trans gt
      (by decide) (by decide) :
      RegsPreserved [.x7,.x13,.x14,.x24,.x25,.x28,.x29,.x30,.x31] s t).mono (by decide))

shrincs_block askBlock := symRun {} askCode 0x1000#64 4
shrincs_block reduceBlock := symRun {} reduceCode 0x1000#64 8

structure JoinBlocks (image : Image) (b : Word) : Prop where
  pkt : CodeAt image (b+264) packetCode
  ask : CodeAt image (b+320) askCode
  ec : CodeAt image (b+336) ecallCode
  red : CodeAt image (b+340) reduceCode

structure HashBlocks (im : Image) (pc : Word) : Prop where
  ask : CodeAt im (pc+320) askCode
  ec : CodeAt im (pc+336) ecallCode
  red : CodeAt im (pc+340) reduceCode

theorem JoinBlocks.hash (hc : JoinBlocks im pc) : HashBlocks im pc := ⟨hc.ask,hc.ec,hc.red⟩

theorem reduce_at (hc : HashBlocks im pc) (s : MachineState) (hp : s.pc = pc+340)
    (a : BitVec 256) (addr : s.getReg .x12 = 0x1040) (m : s.getReg .x23 = 135)
    (w0 : s.getMem 0x1040 = a.extractLsb' 0 64)
    (w1 : s.getMem 0x1048 = a.extractLsb' 64 64)
    (w2 : s.getMem 0x1050 = a.extractLsb' 128 64) :
    ∃ t, Steps im s 8 11 t ∧ t.pc = pc+372 ∧
      t.getReg .x13 = nodeLo0 (merkleNodeOf a) ∧ t.getReg .x14 = nodeLo1 (merkleNodeOf a) ∧
      RegsPreserved [.x6,.x13,.x14] s t ∧ ∀ x, t.getMem x = s.getMem x := by
  have c : CodeAt im (pc+340) reduceCode := hc.red
  have z := symRun_reloc reduceBlock rfl c s hp (by
    simp only [Result.obligs,reduceBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,addr]
    decide)
  obtain ⟨lo,hi,_⟩ := merkleNodeOf_parts a
  refine ⟨_,z,bv_reloc_off pc 340 4128 372 rfl,?_,?_,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · change s.getMem (s.getReg .x12) = _
    rw [addr,w0,lo]
  · change (rv64_remu (s.getMem (s.getReg .x12+16#64)) (s.getReg .x23) <<< 56) |||
      ((s.getMem (s.getReg .x12+8#64) <<< 8) >>> 8) = _
    rw [addr,m,show (0x1040:Word)+16#64 = 0x1050 from rfl,show (0x1040:Word)+8#64 = 0x1048 from rfl,
      w1,w2,hi,BitVec.or_comm]
    rfl

theorem hash_at (hc : HashBlocks im pc) (s : MachineState) (hp : s.pc = pc+320)
    (base : s.getReg .x22 = 0x1000) (m : s.getReg .x23 = 135) {q : Query} (pkt : Packet s q) :
    Amt im s (hQuery q) 15 fun t a _ calls =>
      calls = 1 ∧ t.pc = pc+372 ∧ t.getReg .x13 = nodeLo0 (merkleNodeOf a) ∧
      t.getReg .x14 = nodeLo1 (merkleNodeOf a) ∧
      RegsPreserved [.x5,.x6,.x10,.x11,.x12,.x13,.x14] s t ∧
      MemEqOutside [(0x1040,0x1060)] s t := by
  obtain ⟨w,rfl,words⟩ := pkt
  have c : CodeAt im (pc+320) askCode := hc.ask
  have ru := symRun_reloc askBlock rfl c s hp trivial
  let u := askBlock.res.st.toState s (askBlock.res.pc.eval s + (pc+320-4096#64))
  have pu : u.pc = pc+336 := bv_reloc_off pc 320 4112 336 rfl
  have g : RegsPreserved [.x5,.x10,.x11,.x12] s u := SymState.regsPreserved rfl s _
  have x10 : u.getReg .x10 = 0x1000#64 := base
  have x11 : u.getReg .x11 = 64#64 := rfl
  have x12 : u.getReg .x12 = 0x1040#64 := by
    change s.getReg .x22+64#64 = _
    rw [base]; rfl
  have hf : fetch im u = some (.base .ECALL) :=
    (CodeAt.fetch_at hc.ec 0 0x00000073#32 rfl u (by simpa using pu)).trans decode_ecall
  have hv := hashArgumentsValid_of u _ _ 1 x10 x11 x12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hq := hashInput_eq_mkQuery u _ 1 le_rfl w x10 x11 (by decide) (by decide) words
  refine Amt.steps (k1 := 4) (K := 11) ru le_rfl le_rfl ?_
  refine (SimRun.then_steps_var (M := 8) (SimRun.of_hash hf rfl hv hq) ?_).conseq
    (by decide) (fun _ _ _ a _ => a)
  rintro _ a _ ⟨rfl,rfl⟩ _
  have hw := writeHash_getMem_words u a
  rw [x12] at hw
  obtain ⟨t,z,pt,lo,hi,gt,mt⟩ := reduce_at hc (writeHash u a)
    (by rw [writeHash_pc,pu,BitVec.add_assoc]; rfl) a (by rw [writeHash_getReg,x12]; rfl)
    (by rw [writeHash_getReg,g _ (by decide),m]) hw.1 hw.2.1 hw.2.2.1
  refine ⟨8,11,t,le_rfl,z,11,le_rfl,by change 9 ≤ 11; decide,le_rfl,rfl,pt,lo,hi,?_,?_⟩
  · intro r hr
    have a1 : r ∉ [Reg.x6,.x13,.x14] := fun h => hr ((by decide : ∀ i ∈ [Reg.x6,.x13,.x14], i ∈ [Reg.x5,.x6,.x10,.x11,.x12,.x13,.x14]) r h)
    have a2 : r ∉ [Reg.x5,.x10,.x11,.x12] := fun h => hr ((by decide : ∀ i ∈ [Reg.x5,.x10,.x11,.x12], i ∈ [Reg.x5,.x6,.x10,.x11,.x12,.x13,.x14]) r h)
    rw [gt r a1,writeHash_getReg,g r a2]
  · intro x hx
    have hh := hx (0x1040,0x1060) (by simp)
    rw [mt,writeHash_getMem_ne u a x]
    · rfl
    all_goals rw [x12]; intro eq; have := congrArg BitVec.toNat eq; simp at this; omega

theorem hash_core (hc : JoinBlocks im pc) (s : MachineState) (hp : s.pc = pc+320)
    (base : s.getReg .x22 = 0x1000) (m : s.getReg .x23 = 135) {q : Query} (pkt : Packet s q) :
    Amt im s (hQuery q) 15 fun t a _ calls =>
      calls = 1 ∧ t.pc = pc+372 ∧ t.getReg .x13 = nodeLo0 (merkleNodeOf a) ∧
      t.getReg .x14 = nodeLo1 (merkleNodeOf a) ∧
      RegsPreserved [.x5,.x6,.x10,.x11,.x12,.x13,.x14] s t ∧
      MemEqOutside [(0x1040,0x1060)] s t :=
  hash_at hc.hash s hp base m pkt

theorem hash_g_inline (hc : HashBlocks im pc) : HashG im (pc+320) (pc+372) :=
  fun s hp base m _ pkt => (hash_at hc s hp base m pkt).mono (by decide) fun _ _ _ _ _ ⟨c,pt,lo,hi,g,mem⟩ =>
    ⟨c,pt,lo,hi,g.mono (by decide),mem⟩

shrincs_block packetBlock := symRun { noAlias := true } packetCode 0x1000#64 14

private theorem packet_oblig (s : MachineState) (i x y : Nat)
    (hi : i < 1024) (node : Here s i) (base : s.getReg .x22 = 0x1000#64)
    (l : s.getReg .x13 = BitVec.ofNat 64 x) (r : s.getReg .x14 = BitVec.ofNat 64 y)
    (ax : x%8 = 0) (lx : 0x700000 ≤ x) (bx : x+16 ≤ MEMORY_BYTES)
    (ay : y%8 = 0) (ly : 0x700000 ≤ y) (by' : y+16 ≤ MEMORY_BYTES) :
    packetBlock.res.obligs s := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  simp only [Result.obligs,packetBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,node.row,
    base,l,r,stateAddr,accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq,
    BitVec.toNat_add,BitVec.toNat_ofNat]
  repeat' apply And.intro
  all_goals first | exact True.intro | omega | (intro h; have := congrArg BitVec.toNat h; simp at this; omega)

def packetState (s : MachineState) (z : Word) := packetBlock.res.st.toState s z

private theorem packet_mem (s : MachineState) (z : Word)
    (base : s.getReg .x22 = 0x1000#64) :
    MemEqOutside [(0x1000,0x1008),(0x1010,0x1040)] s (packetState s z) := by
  apply SymState.memEqOutside s _
  intro kv hkv a ha
  have h0 := ha (0x1000,0x1008) (by simp)
  have h1 := ha (0x1010,0x1040) (by simp)
  simp only [packetBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hkv
  rcases hkv with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval,E.eval,base] at this; omega)

private theorem packet_words (s : MachineState) (z : Word)
    (base : s.getReg .x22 = 0x1000#64) :
    let t := packetState s z
    t.getMem 4096#64 = s.getMem (s.getReg .x9 + 16#64) ∧
    t.getMem 4112#64 = s.getMem (s.getReg .x13) ∧
    t.getMem 4120#64 = s.getMem (s.getReg .x13+8#64) ∧
    t.getMem 4128#64 = s.getMem (s.getReg .x14) ∧
    t.getMem 4136#64 = s.getMem (s.getReg .x14+8#64) ∧
    t.getMem 4144#64 = 0 ∧ t.getMem 4152#64 = 0 := by
  simp [packetState,SymState.toState_getMem,packetBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,base]

theorem packet_at (hc : JoinBlocks im pc) (s : MachineState) (hp : s.pc = pc+264)
    {i x y layer treeId : Nat} (hi : i < 1024) (node : Here s i) (base : s.getReg .x22 = 0x1000#64)
    (l : s.getReg .x13 = BitVec.ofNat 64 x) (r : s.getReg .x14 = BitVec.ofNat 64 y)
    (ax : x%8 = 0) (lx : 0x700000 ≤ x) (bx : x+16 ≤ MEMORY_BYTES)
    (ay : y%8 = 0) (ly : 0x700000 ≤ y) (by' : y+16 ≤ MEMORY_BYTES)
    (tree : s.getMem 0x1008 = BitVec.ofNat 64 treeId)
    {v w : Node} (vl : Val s x v) (vr : Val s y w)
    {k j : Nat} (header : i ≠ 1 → s.getMem (BitVec.ofNat 64 (stateAddr i+16)) =
      packHdr0 0 KIND_H_HT layer j (k-1) 0 0) :
    ∃ t, Steps im s 14 14 t ∧ t.pc = (if i = 1 then pc+584 else pc+320) ∧
      RegsPreserved [.x6,.x7,.x28,.x29] s t ∧
      MemEqOutside [(0x1000,0x1008),(0x1010,0x1040)] s t ∧
      (i ≠ 1 → Packet t (wireHN layer treeId j (k-1) 0 v w)) := by
  have c : CodeAt im (pc+264) packetCode := hc.pkt
  have a := symRun_reloc packetBlock rfl c s hp (packet_oblig s i x y hi node base l r ax lx bx ay ly by')
  let z := packetBlock.res.pc.eval s + (pc+264-4096#64)
  have mem := packet_mem s z base
  refine ⟨packetState s z,a,?_,SymState.regsPreserved rfl s _,mem,?_⟩
  · change (if s.getReg .x8 == 1#64 then 4416#64 else 4152#64) + (pc+264-4096#64) = _
    have eq : s.getReg .x8 = 1#64 ↔ i = 1 := by
      rw [node.id,← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega)]; rfl
    by_cases h : s.getReg .x8 = 1#64
    · simpa [h,eq.mp h] using bv_reloc_off pc 264 4416 584 rfl
    · simpa [h,mt eq.mpr h] using bv_reloc_off pc 264 4152 320 rfl
  · intro hn
    obtain ⟨w0,w2,w3,w4,w5,w6,w7⟩ := packet_words s z base
    rw [node.row,bv_ofNat_add (stateAddr i) 16,header hn] at w0
    rw [l,vl.1] at w2
    rw [l,bv_ofNat_add x 8,vl.2.1] at w3
    rw [r,vr.1] at w4
    rw [r,bv_ofNat_add y 8,vr.2.1] at w5
    have mask : hiMaskOf [v,w] = 0 := by rw [hiMaskOf_pair,vl.2.2,vr.2.2]
    unfold wireHN wireCircuit
    rw [mask]
    refine ⟨_,rfl,?_⟩
    intro n h
    interval_cases n
    · exact w0
    · exact (mem 4104#64 (by decide)).trans tree
    exacts [w2,w3,w4,w5,w6,w7]

theorem packet_core (hc : JoinBlocks im pc) (s : MachineState) (hp : s.pc = pc+264)
    {i x y : Nat} (hi : i < 412) (node : Here s i) (base : s.getReg .x22 = 0x1000#64)
    (l : s.getReg .x13 = BitVec.ofNat 64 x) (r : s.getReg .x14 = BitVec.ofNat 64 y)
    (ax : x%8 = 0) (lx : 0x700000 ≤ x) (bx : x+16 ≤ MEMORY_BYTES)
    (ay : y%8 = 0) (ly : 0x700000 ≤ y) (by' : y+16 ≤ MEMORY_BYTES)
    (tree : s.getMem 0x1008 = 0)
    {v w : Node} (vl : Val s x v) (vr : Val s y w)
    {k j : Nat} (header : i ≠ 1 → s.getMem (BitVec.ofNat 64 (stateAddr i+16)) =
      packHdr0 0 KIND_H_HT 3 j (k-1) 0 0) :
    ∃ t, Steps im s 14 14 t ∧ t.pc = (if i = 1 then pc+584 else pc+320) ∧
      RegsPreserved [.x6,.x7,.x28,.x29] s t ∧
      MemEqOutside [(0x1000,0x1008),(0x1010,0x1040)] s t ∧
      (i ≠ 1 → Packet t (wireHN 3 0 j (k-1) 0 v w)) :=
  packet_at (layer := 3) (treeId := 0) hc s hp (by omega) node base l r ax lx bx ay ly by'
    tree vl vr header

/-! Yukon XO: the walk's packet (`packetCodeW`), whose exit lands 4 bytes nearer (the walk is a word shorter). -/

shrincs_block packetBlockW := symRun { noAlias := true } packetCodeW 0x1000#64 14

private theorem packet_obligW (s : MachineState) (i x y : Nat)
    (hi : i < 1024) (node : Here s i) (base : s.getReg .x22 = 0x1000#64)
    (l : s.getReg .x13 = BitVec.ofNat 64 x) (r : s.getReg .x14 = BitVec.ofNat 64 y)
    (ax : x%8 = 0) (lx : 0x700000 ≤ x) (bx : x+16 ≤ MEMORY_BYTES)
    (ay : y%8 = 0) (ly : 0x700000 ≤ y) (by' : y+16 ≤ MEMORY_BYTES) :
    packetBlockW.res.obligs s := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  simp only [Result.obligs,packetBlockW.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,node.row,
    base,l,r,stateAddr,accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq,
    BitVec.toNat_add,BitVec.toNat_ofNat]
  repeat' apply And.intro
  all_goals first | exact True.intro | omega | (intro h; have := congrArg BitVec.toNat h; simp at this; omega)

def packetStateW (s : MachineState) (z : Word) := packetBlockW.res.st.toState s z

private theorem packet_memW (s : MachineState) (z : Word)
    (base : s.getReg .x22 = 0x1000#64) :
    MemEqOutside [(0x1000,0x1008),(0x1010,0x1040)] s (packetStateW s z) := by
  apply SymState.memEqOutside s _
  intro kv hkv a ha
  have h0 := ha (0x1000,0x1008) (by simp)
  have h1 := ha (0x1010,0x1040) (by simp)
  simp only [packetBlockW.res,List.mem_cons,List.not_mem_nil,or_false] at hkv
  rcases hkv with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval,E.eval,base] at this; omega)

private theorem packet_wordsW (s : MachineState) (z : Word)
    (base : s.getReg .x22 = 0x1000#64) :
    let t := packetStateW s z
    t.getMem 4096#64 = s.getMem (s.getReg .x9 + 16#64) ∧
    t.getMem 4112#64 = s.getMem (s.getReg .x13) ∧
    t.getMem 4120#64 = s.getMem (s.getReg .x13+8#64) ∧
    t.getMem 4128#64 = s.getMem (s.getReg .x14) ∧
    t.getMem 4136#64 = s.getMem (s.getReg .x14+8#64) ∧
    t.getMem 4144#64 = 0 ∧ t.getMem 4152#64 = 0 := by
  simp [packetStateW,SymState.toState_getMem,packetBlockW.res,memEval,Addr.eval,E.eval,BinOp.eval,base]

theorem packet_g_inline (c : CodeAt im (pc+264) packetCodeW) : PktG im pc (pc+264) (pc+320) := by
  intro s hp i x y layer treeId hi node base l r ax lx bx ay ly by' tree v w vl vr k j header
  have a := symRun_reloc packetBlockW rfl c s hp (packet_obligW s i x y hi node base l r ax lx bx ay ly by')
  let z := packetBlockW.res.pc.eval s + (pc+264-4096#64)
  have mem := packet_memW s z base
  refine ⟨packetStateW s z,14,by decide,a,?_,
    (SymState.regsPreserved (clob := [.x6,.x7,.x28,.x29]) rfl s _).mono (by decide),mem,?_⟩
  · change (if s.getReg .x8 == 1#64 then 4412#64 else 4152#64) + (pc+264-4096#64) = _
    have eq : s.getReg .x8 = 1#64 ↔ i = 1 := by
      rw [node.id,← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega)]; rfl
    by_cases h : s.getReg .x8 = 1#64
    · simpa [h,eq.mp h] using bv_reloc_off pc 264 4412 580 rfl
    · simpa [h,mt eq.mpr h] using bv_reloc_off pc 264 4152 320 rfl
  · intro hn
    obtain ⟨w0,w2,w3,w4,w5,w6,w7⟩ := packet_wordsW s z base
    rw [node.row,bv_ofNat_add (stateAddr i) 16,header hn] at w0
    rw [l,vl.1] at w2
    rw [l,bv_ofNat_add x 8,vl.2.1] at w3
    rw [r,vr.1] at w4
    rw [r,bv_ofNat_add y 8,vr.2.1] at w5
    have mask : hiMaskOf [v,w] = 0 := by rw [hiMaskOf_pair,vl.2.2,vr.2.2]
    unfold wireHN wireCircuit
    rw [mask]
    refine ⟨_,rfl,?_⟩
    intro n h
    interval_cases n
    · exact w0
    · exact (mem 4104#64 (by decide)).trans tree
    exacts [w2,w3,w4,w5,w6,w7]

shrincs_block leafBlock := symRun { noAlias := true } leafCode 0x1000#64 28

private theorem leaf_oblig (s : MachineState) (i x : Nat) (hi : i < 2048)
    (node : Here s i) (base : s.getReg .x22 = 0x1000#64)
    (ptr : s.getReg .x7 = BitVec.ofNat 64 x)
    (ax : x%8 = 0) (lx : 0xd4000 ≤ x) (bx : x+72 ≤ MEMORY_BYTES) :
    leafBlock.res.obligs s := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  simp only [Result.obligs,leafBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,node.row,
    base,ptr,stateAddr,accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq,
    BitVec.toNat_add,BitVec.toNat_ofNat]
  repeat' apply And.intro
  all_goals first | exact True.intro | omega | (intro h; have := congrArg BitVec.toNat h; simp at this; omega)

def leafState (s : MachineState) (z : Word) := leafBlock.res.st.toState s z

private theorem leaf_mem (s : MachineState) (z : Word)
    (base : s.getReg .x22 = 0x1000#64) :
    MemEqOutside [(0x1000,0x1008),(0x1010,0x1040)] s (leafState s z) := by
  apply SymState.memEqOutside s _
  intro kv hkv a ha
  have h0 := ha (0x1000,0x1008) (by simp)
  have h1 := ha (0x1010,0x1040) (by simp)
  simp only [leafBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hkv
  rcases hkv with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval,E.eval,base] at this; omega)

private theorem leaf_words (s : MachineState) (z : Word)
    (base : s.getReg .x22 = 0x1000#64) :
    let t := leafState s z
    let x := s.getReg .x7
    t.getMem 4096#64 = s.getMem (s.getReg .x9 + 16#64) ||| (s.getReg .x6 <<< 33) |||
      (s.getMem (x+16#64) <<< 40) ||| (s.getMem (x+40#64) <<< 41) |||
        (s.getMem (x+64#64) <<< 42) ∧
    t.getMem 4112#64 = s.getMem x ∧ t.getMem 4120#64 = s.getMem (x+8#64) ∧
    t.getMem 4128#64 = s.getMem (x+24#64) ∧ t.getMem 4136#64 = s.getMem (x+32#64) ∧
    t.getMem 4144#64 = s.getMem (x+48#64) ∧ t.getMem 4152#64 = s.getMem (x+56#64) := by
  simp [leafState,SymState.toState_getMem,leafBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,base]

private theorem leaf_mask (a b c : Node) :
    (BitVec.ofNat 64 (nodeHiBit a) <<< 40) ||| (BitVec.ofNat 64 (nodeHiBit b) <<< 41) |||
      (BitVec.ofNat 64 (nodeHiBit c) <<< 42) = BitVec.ofNat 64 (hiMaskOf [a,b,c]) <<< 40 := by
  rw [← Z.mask3,BitVec.shiftLeft_or_distrib,BitVec.shiftLeft_or_distrib,
    ← BitVec.shiftLeft_add,← BitVec.shiftLeft_add]

theorem leaf_g_inline (code : CodeAt im (pc+48) leafCode) : LeafG im pc (pc+320) := by
  intro s hp i lf n treeId layer hi hl hn node base tree nonce ptr hdr a b c ha hb hd
  have st := symRun_reloc leafBlock rfl code s hp (leaf_oblig s i _ hi node base ptr
    (by omega) (by omega) (by unfold MEMORY_BYTES; omega))
  let z := leafBlock.res.pc.eval s + (pc+48-4096#64)
  have mem := leaf_mem s z base
  refine ⟨leafState s z,st,bv_reloc_off pc 48 4368 320 rfl,
    (congrArg (· + 1#64) nonce).trans (bv_ofNat_add n 1),rfl,
    SymState.regsPreserved rfl s _,mem,?_⟩
  obtain ⟨w0,w2,w3,w4,w5,w6,w7⟩ := leaf_words s z base
  obtain ⟨a0,a1,a2⟩ := ha
  obtain ⟨b0,b1,b2⟩ := hb
  obtain ⟨c0,c1,c2⟩ := hd
  rw [BitVec.add_assoc] at b1 b2 c1 c2
  change s.getMem (s.getReg .x7+40#64) = _ at b2
  change s.getMem (s.getReg .x7+64#64) = _ at c2
  rw [node.row,bv_ofNat_add (stateAddr i) 16,hdr,nonce,a2,b2,c2,
    BitVec.or_assoc (Z.leafHdr layer lf ||| _),BitVec.or_assoc (Z.leafHdr layer lf ||| _),
    leaf_mask,BitVec.or_assoc,BitVec.or_comm (BitVec.ofNat 64 n <<< 33),← BitVec.or_assoc,
    Z.header3 layer.isLt (by omega) hn] at w0
  unfold Fold.wireFoldLeaf wireCircuit
  refine ⟨_,rfl,?_⟩
  intro j hj
  interval_cases j
  · exact w0
  · exact (mem 4104#64 (by decide)).trans tree
  exacts [w2.trans a0,w3.trans a1,w4.trans b0,w5.trans b1,w6.trans c0,w7.trans c1]

/-- Yukon K18 L1 + P6a: the inline `walkBody` as a `WalkW`, for any `ra`. -/
theorem walk_w (hc : CodeAt im pc walkBody) (ra : Word) : WalkW im pc ra 0 :=
  have q := walk_queue hc
  ⟨q.look,q.down,q.gate,CodeAt.sub hc 10 2 (by decide),
    ⟨pc+264,pc+320,
      pair_g_inline ⟨q.look,q.down,q.gate,q.select,q.left,q.right,q.ptr,q.flip,pop_w q.pop⟩,
      leaf_g_inline (CodeAt.sub hc 12 28 (by decide)),
      packet_g_inline (CodeAt.sub hc 66 14 (by decide)),
      hash_g_inline ⟨CodeAt.sub hc 80 4 (by decide),CodeAt.sub hc 84 1 (by decide),
        CodeAt.sub hc 85 8 (by decide)⟩⟩,
    (walk_at hc).put.gen ra,Nat.zero_le _⟩

/-! Yukon P6a shared subroutines: `childPairSub` (25w), `packSub` (14w), `hashRedSub` (14w), `leafCodeP6` (28w). -/

def childPairPtrSub : List (BitVec 32) := ptrCode ++ flipCode ++ [0x00028067#32]
def childPairSub : List (BitVec 32) := selectCode ++ leftCode ++ rightCode ++ childPairPtrSub
def packSub : List (BitVec 32) := packetCode.take 13 ++ [0x00028067#32]
def hashRedSub : List (BitVec 32) := askCode ++ ecallCode ++ reduceCode ++ [0x00038067#32]
def leafCodeP6 : List (BitVec 32) := leafCode.take 27 ++ [0x0200006f#32]

shrincs_block packBodyB := symRun { noAlias := true } (packetCode.take 13) 0x1000#64 13
shrincs_block leafBlockP6 := symRun { noAlias := true } leafCodeP6 0x1000#64 28

theorem jal_step {site target : Word} {rd : Reg} {w : BitVec 32} {off : BitVec 21}
    (hc : CodeAt im site [w]) (dec : decodeInstruction w = some (.base (.JAL rd off)))
    (tgt : site + signExtend21 off = target) (s : MachineState) (hp : s.pc = site) :
    let u := (s.setReg rd (site+4)).setPC target
    Steps im s 1 1 u ∧ u.pc = target ∧ u.getReg rd = (if rd = .x0 then 0 else site+4) ∧
      RegsPreserved [rd] s u ∧ ∀ a, u.getMem a = s.getMem a := by
  intro u
  have hf : fetch im s = some (.base (.JAL rd off)) :=
    (CodeAt.fetch_at hc 0 w rfl s (by simpa using hp)).trans dec
  have hs : ordinaryStep s (.base (.JAL rd off)) = some u := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,u,hp,tgt]
  refine ⟨Steps.step hf hs (Steps.refl _),rfl,?_,
    setReg_regsPreserved (clob := [rd]) (rd := rd) (by simp) s _,
    fun _ => by cases rd <;> rfl⟩
  by_cases h0 : rd = .x0
  · subst h0; simp [MachineState.getReg]
  · simp [u,h0,MachineState.getReg_setReg_eq h0]

theorem jal0_step {site target : Word} {w : BitVec 32} {off : BitVec 21}
    (hc : CodeAt im site [w]) (dec : decodeInstruction w = some (.base (.JAL .x0 off)))
    (tgt : site + signExtend21 off = target) (s : MachineState) (hp : s.pc = site) :
    Steps im s 1 1 (s.setPC target) := by
  have hf : fetch im s = some (.base (.JAL .x0 off)) :=
    (CodeAt.fetch_at hc 0 w rfl s (by simpa using hp)).trans dec
  have hs : ordinaryStep s (.base (.JAL .x0 off)) = some (s.setPC target) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,hp,tgt]
  exact Steps.step hf hs (Steps.refl _)

theorem jalr0_step {site target : Word} {rs : Reg} {w : BitVec 32}
    (hc : CodeAt im site [w]) (dec : decodeInstruction w = some (.base (.JALR .x0 rs 0)))
    (s : MachineState) (hp : s.pc = site) (hr : s.getReg rs = target) (ev : target &&& ~~~1#64 = target) :
    Steps im s 1 1 (s.setPC target) := by
  have hf : fetch im s = some (.base (.JALR .x0 rs 0)) :=
    (CodeAt.fetch_at hc 0 w rfl s (by simpa using hp)).trans dec
  have hs : ordinaryStep s (.base (.JALR .x0 rs 0)) = some (s.setPC target) := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,signExtend12,hr]
    change some (s.setPC ((target + 0#64) &&& ~~~1#64)) = some (s.setPC target)
    rw [BitVec.add_zero,ev]
  exact Steps.step hf hs (Steps.refl _)

theorem childPairPtrSub_run {sub ret : Word} (hc : CodeAt im sub childPairPtrSub)
    (s : MachineState) (hp : s.pc = sub) (hx5 : s.getReg .x5 = ret) (ev : ret &&& ~~~1#64 = ret)
    {d : Plan} {i st : Nat} {p : Nat × Nat} (hi : i < 1024)
    (base : s.getReg .x7 = BitVec.ofNat 64 (stateAddr (2*i))) (side : (s.getReg .x28).toNat = st%2)
    (left : s.getReg .x24 = BitVec.ofNat 64 (p.1+1)) (right : s.getReg .x25 = BitVec.ofNat 64 (p.2+1))
    (bl : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr (2*i)+8))) 0).toNat = d.entry (2*i))
    (br : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr (2*i+1)+8))) 0).toNat = d.entry (2*i+1)) :
    let l := BitVec.ofNat 64 (d.entry (2*i)+24*p.1)
    let r := BitVec.ofNat 64 (d.entry (2*i+1)+24*p.2)
    ∃ t k, (k = 15 ∨ k = 16) ∧ Steps im s k k t ∧ t.pc = ret ∧
      t.getReg .x13 = l ∧ t.getReg .x14 = r ∧ t.getReg .x29 = (if st%2 = 1 then r else l) ∧
      RegsPreserved [.x13,.x14,.x29,.x30,.x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  intro l r
  have cptr : CodeAt im sub ptrCode := by
    have h := CodeAt.sub hc 0 14 (by decide); rwa [show BitVec.ofNat 64 (4*0) = 0#64 from rfl,BitVec.add_zero] at h
  have cflip : CodeAt im (sub+56) flipCode := CodeAt.sub hc 14 1 (by decide)
  have cret : CodeAt im (sub+60) [0x00028067#32] := CodeAt.sub hc 15 1 (by decide)
  have step := symRun_reloc ptrBlock rfl cptr s hp (by
    simp only [Result.obligs,ptrBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]; omega)
  let u := ptrBlock.res.st.toState s (ptrBlock.res.pc.eval s + (sub-4096#64))
  have gu : RegsPreserved [.x13,.x14,.x29,.x30,.x31] s u := SymState.regsPreserved rfl s _
  have ul : u.getReg .x13 = l := by
    simp only [u,SymState.toState_getReg,ptrBlock.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,
      LoadKind.fromWord,base,left,bv_ofNat_add (stateAddr (2*i)) 8]
    apply ref_addr; rw [← bl]; simp; omega
  have ur : u.getReg .x14 = r := by
    simp only [u,SymState.toState_getReg,ptrBlock.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,
      LoadKind.fromWord,base,right,bv_ofNat_add (stateAddr (2*i)) 72,
      show stateAddr (2*i)+72 = stateAddr (2*i+1)+8 by unfold stateAddr; omega]
    apply ref_addr; rw [← br]; simp; omega
  have up : u.pc = if st%2 = 0 then sub+60 else sub+56 := by
    change (if s.getReg .x28 == 0#64 then 4156#64 else 4152#64) + (sub-4096#64) = _
    have eq : s.getReg .x28 = 0#64 ↔ st%2 = 0 := by rw [← BitVec.toNat_inj,side]; rfl
    by_cases z : s.getReg .x28 = 0#64
    · simpa [z,eq.mp z] using bv_reloc_pc0 sub 60
    · simpa [z,mt eq.mpr z] using bv_reloc_pc0 sub 56
  rcases Nat.mod_two_eq_zero_or_one st with e|e
  · rw [if_pos e] at up
    have rstep := jalr0_step cret rfl u up ((gu _ (by decide)).trans hx5) ev
    exact ⟨_,15,Or.inl rfl,step.trans rstep,rfl,ul,ur,by rw [if_neg (by omega)]; exact ul,gu,fun _ => rfl⟩
  · rw [if_neg (by omega)] at up
    have z := symRun_reloc flipBlock rfl cflip u up trivial
    let v := flipBlock.res.st.toState u (flipBlock.res.pc.eval u + (sub+56-4096#64))
    have gv : RegsPreserved [.x29] u v := SymState.regsPreserved rfl u _
    have g : RegsPreserved [.x13,.x14,.x29,.x30,.x31] s v := gu.trans gv (by decide) (by decide)
    have rstep := jalr0_step cret rfl v (bv_reloc_off sub 56 4100 60 rfl) ((g _ (by decide)).trans hx5) ev
    exact ⟨_,16,Or.inr rfl,(step.trans z).trans rstep,rfl,ul,ur,by rw [if_pos e]; exact ur,g,fun _ => rfl⟩

theorem childPairPtrSub_call {site sub : Word} {w : BitVec 32} {off : BitVec 21}
    (cCall : CodeAt im site [w]) (dec : decodeInstruction w = some (.base (.JAL .x5 off)))
    (tgt : site + signExtend21 off = sub) (ev : (site+4) &&& ~~~1#64 = site+4)
    (hc : CodeAt im sub childPairPtrSub) (s : MachineState) (hp : s.pc = site)
    {d : Plan} {i st : Nat} {p : Nat × Nat} (hi : i < 1024)
    (base : s.getReg .x7 = BitVec.ofNat 64 (stateAddr (2*i))) (side : (s.getReg .x28).toNat = st%2)
    (left : s.getReg .x24 = BitVec.ofNat 64 (p.1+1)) (right : s.getReg .x25 = BitVec.ofNat 64 (p.2+1))
    (bl : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr (2*i)+8))) 0).toNat = d.entry (2*i))
    (br : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr (2*i+1)+8))) 0).toNat = d.entry (2*i+1)) :
    let l := BitVec.ofNat 64 (d.entry (2*i)+24*p.1)
    let r := BitVec.ofNat 64 (d.entry (2*i+1)+24*p.2)
    ∃ t k, (k = 16 ∨ k = 17) ∧ Steps im s k k t ∧ t.pc = site+4 ∧
      t.getReg .x13 = l ∧ t.getReg .x14 = r ∧ t.getReg .x29 = (if st%2 = 1 then r else l) ∧
      RegsPreserved [.x5,.x13,.x14,.x29,.x30,.x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨r0,p0,x5,g0,m0⟩ := jal_step cCall dec tgt s hp
  obtain ⟨t,k,hk,r1,pt,tl,tr,tp,g1,m1⟩ := childPairPtrSub_run hc _ p0 x5 ev hi
    ((g0 _ (by decide)).trans base) (by rw [g0 _ (by decide)]; exact side)
    ((g0 _ (by decide)).trans left) ((g0 _ (by decide)).trans right)
    (by rw [m0]; exact bl) (by rw [m0]; exact br)
  exact ⟨t,1+k,by omega,r0.trans r1,pt,tl,tr,tp,g0.trans g1 (by decide) (by decide),fun a => (m1 a).trans (m0 a)⟩

theorem childPairSub_call {site sub : Word} {w : BitVec 32} {off : BitVec 21}
    (cCall : CodeAt im site [w]) (dec : decodeInstruction w = some (.base (.JAL .x5 off)))
    (tgt : site + signExtend21 off = sub) (ev : (site+4) &&& ~~~1#64 = site+4)
    (hc : CodeAt im sub childPairSub) (s : MachineState) (hp : s.pc = site)
    {d : Plan} {i st : Nat} {p : Nat × Nat} {q : List (Nat × Nat)}
    (hi : i < 1024) (node : Here s i) (cur : Cursor d s i st (p::q))
    (head : (s.getReg .x6).toNat = headAt s i)
    (cl : countAt s (stateAddr (2*i)) = (st+1)/2) (cr : countAt s (stateAddr (2*i+1)) = st/2)
    (bl : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr (2*i)+8))) 0).toNat = d.entry (2*i))
    (br : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr (2*i+1)+8))) 0).toNat = d.entry (2*i+1))
    (lt : p.1 < (st+1)/2 ∧ p.2 < st/2) :
    let l := BitVec.ofNat 64 (d.entry (2*i)+24*p.1)
    let r := BitVec.ofNat 64 (d.entry (2*i+1)+24*p.2)
    ∃ t k, k ≤ 24 ∧ Steps im s k k t ∧ t.pc = site+4 ∧
      t.getReg .x24 = BitVec.ofNat 64 (p.1+1) ∧ t.getReg .x25 = BitVec.ofNat 64 (p.2+1) ∧
      t.getReg .x13 = l ∧ t.getReg .x14 = r ∧ t.getReg .x29 = (if st%2 = 1 then r else l) ∧
      RegsPreserved [.x5,.x7,.x13,.x14,.x24,.x25,.x28,.x29,.x30,.x31] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  intro l r
  obtain ⟨r0,p0,x5,g0,m0⟩ := jal_step cCall dec tgt s hp
  have cs : CodeAt im sub selectCode := by
    have h := CodeAt.sub hc 0 4 (by decide); rwa [show BitVec.ofNat 64 (4*0) = 0#64 from rfl,BitVec.add_zero] at h
  have cL : CodeAt im (sub+16) leftCode := CodeAt.sub hc 4 3 (by decide)
  have cR : CodeAt im (sub+28) rightCode := CodeAt.sub hc 7 2 (by decide)
  have cP : CodeAt im (sub+36) childPairPtrSub := CodeAt.sub hc 9 16 (by decide)
  have n0 := node.keep g0 (by decide)
  let s0 := (s.setReg .x5 (site+4)).setPC sub
  have s0_8 : s0.getReg .x8 = BitVec.ofNat 64 i := n0.id
  have s0_9 : s0.getReg .x9 = BitVec.ofNat 64 (stateAddr i) := n0.row
  have s0_18 : s0.getReg .x18 = 0x40000 := n0.base
  have s0_mem (a : Word) : s0.getMem a = s.getMem a := m0 a
  -- Run select + left/right directly using selectBlock / leftBlock / rightBlock
  have stepS := symRun_reloc selectBlock rfl cs s0 p0 (by
    simp only [Result.obligs,selectBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,s0_9,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]; omega)
  let u := selectBlock.res.st.toState s0 (selectBlock.res.pc.eval s0 + (sub-4096#64))
  have sel0 : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr i+24))) 1).toNat = st%2 := by
    have := cur.1; omega
  let v := (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr i+24))) 1).zeroExtend 64
  have vval : v.toNat = st%2 := by unfold v; rw [← sel0]; simp; omega
  have u7 : u.getReg .x7 = BitVec.ofNat 64 (stateAddr (2*i)) := by
    change (s0.getReg .x8 <<< 7) + s0.getReg .x18 = _
    rw [s0_8,s0_18]; apply BitVec.eq_of_toNat_eq; simp [stateAddr,Nat.shiftLeft_eq]; omega
  have u28 : (u.getReg .x28).toNat = st%2 := by
    change ((extractWord32 (s0.getMem (s0.getReg .x9 + 24#64)) 1).zeroExtend 64).toNat = _
    rw [s0_9,s0_mem,bv_ofNat_add (stateAddr i) 24,← sel0]; simp; omega
  have gu : RegsPreserved [.x7,.x28] s0 u := SymState.regsPreserved rfl s0 _
  have pu : u.pc = if st%2 = 0 then sub+28 else sub+16 := by
    change (if (extractWord32 (s0.getMem (s0.getReg .x9 + 24#64)) 1).zeroExtend 64 == 0#64
      then 4124#64 else 4112#64) + (sub-4096#64) = _
    rw [s0_9,s0_mem,bv_ofNat_add (stateAddr i) 24]
    have eq : v = 0#64 ↔ st%2 = 0 := by rw [← BitVec.toNat_inj,vval]; rfl
    by_cases z : v = 0#64
    · simpa [v,z,eq.mp z] using bv_reloc_pc0 sub 28
    · simpa [v,z,mt eq.mpr z] using bv_reloc_pc0 sub 16
  obtain ⟨opp,own⟩ := cur.head.2 _ _ rfl
  have num : u.getReg .x6 = BitVec.ofNat 64 (headAt s i) := by
    rw [gu _ (by decide),g0 _ (by decide),← head]; simp
  have refs : ∃ w k1, (k1 = 6 ∨ k1 = 7) ∧ Steps im s0 k1 k1 w ∧
      w.pc = sub+36 ∧ w.getReg .x7 = BitVec.ofNat 64 (stateAddr (2*i)) ∧ (w.getReg .x28).toNat = st%2 ∧
      w.getReg .x24 = BitVec.ofNat 64 (p.1+1) ∧ w.getReg .x25 = BitVec.ofNat 64 (p.2+1) ∧
      RegsPreserved [.x7,.x28,.x24,.x25] s0 w ∧
      ∀ a, w.getMem a = s.getMem a := by
    rcases Nat.mod_two_eq_zero_or_one st with e|e
    · rw [if_pos e] at pu
      simp only [e,Nat.zero_ne_one,ite_false] at opp own
      have stepR := symRun_reloc rightBlock rfl cR u pu (by
        simp only [Result.obligs,rightBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,u7,
          stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
          BitVec.toNat_add,BitVec.toNat_ofNat]; omega)
      have gr : RegsPreserved [.x24,.x25] u (rightBlock.res.st.toState u (rightBlock.res.pc.eval u + (sub+28-4096#64))) :=
        SymState.regsPreserved rfl u _
      refine ⟨_,6,Or.inl rfl,stepS.trans stepR,bv_reloc_off sub 28 4104 36 rfl,u7,u28,
        by rw [opp]; exact num,?_,gu.trans gr (by decide) (by decide),s0_mem⟩
      change (extractWord32 (u.getMem (u.getReg .x7 + 88#64)) 0).zeroExtend 64 = _
      have um : u.getMem (u.getReg .x7 + 88#64) = s.getMem (u.getReg .x7 + 88#64) := s0_mem _
      rw [um,u7,bv_ofNat_add (stateAddr (2*i)) 88,show stateAddr (2*i)+88 = stateAddr (2*i+1)+24 by unfold stateAddr; omega,
        show p.2+1 = st/2 by omega,← cr,countAt]; apply BitVec.eq_of_toNat_eq; simp
    · rw [if_neg (by omega)] at pu
      simp only [e,ite_true] at opp own
      have stepL := symRun_reloc leftBlock rfl cL u pu (by
        simp only [Result.obligs,leftBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,u7,
          stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
          BitVec.toNat_add,BitVec.toNat_ofNat]; omega)
      have gl : RegsPreserved [.x24,.x25] u (leftBlock.res.st.toState u (leftBlock.res.pc.eval u + (sub+16-4096#64))) :=
        SymState.regsPreserved rfl u _
      refine ⟨_,7,Or.inr rfl,stepS.trans stepL,bv_reloc_off sub 16 4116 36 rfl,u7,u28,
        ?_,by rw [opp]; exact num,gu.trans gl (by decide) (by decide),s0_mem⟩
      change (extractWord32 (u.getMem (u.getReg .x7 + 24#64)) 0).zeroExtend 64 = _
      have um : u.getMem (u.getReg .x7 + 24#64) = s.getMem (u.getReg .x7 + 24#64) := s0_mem _
      rw [um,u7,bv_ofNat_add (stateAddr (2*i)) 24,show p.1+1 = (st+1)/2 by omega,← cl,countAt]
      apply BitVec.eq_of_toNat_eq; simp
  obtain ⟨w,k1,hk1,rw',pw,w7,w28,w24,w25,gw,mw⟩ := refs
  obtain ⟨t,k2,hk2,rt,pt,tl,tr,tp,gt,mt⟩ := childPairPtrSub_run cP w pw ((gw _ (by decide)).trans x5) ev
    hi w7 w28 w24 w25 (by rw [mw]; exact bl) (by rw [mw]; exact br)
  refine ⟨t,1+k1+k2,by omega,(r0.trans rw').trans rt,pt,(gt _ (by decide)).trans w24,
    (gt _ (by decide)).trans w25,tl,tr,tp,?_,fun a => (mt a).trans (mw a)⟩
  exact ((g0.trans gw (by decide) (by decide) :
    RegsPreserved [.x5,.x7,.x24,.x25,.x28] s w).trans gt (by decide) (by decide))

theorem packSub_call {site sub exitPC : Word} {wCall wBeq : BitVec 32} {off : BitVec 21} {boff : BitVec 13}
    (cSite : CodeAt im site [wCall, wBeq]) (dec1 : decodeInstruction wCall = some (.base (.JAL .x5 off)))
    (tgt1 : site + signExtend21 off = sub) (ev : (site+4) &&& ~~~1#64 = site+4)
    (dec2 : decodeInstruction wBeq = some (.base (.BEQ .x8 .x6 boff)))
    (tgt2 : site + 4 + signExtend13 boff = exitPC)
    (hc : CodeAt im sub packSub) (s : MachineState) (hp : s.pc = site)
    {i x y layer treeId : Nat} (hi : i < 1024) (node : Here s i) (base : s.getReg .x22 = 0x1000#64)
    (l : s.getReg .x13 = BitVec.ofNat 64 x) (r : s.getReg .x14 = BitVec.ofNat 64 y)
    (ax : x%8 = 0) (lx : 0x700000 ≤ x) (bx : x+16 ≤ MEMORY_BYTES)
    (ay : y%8 = 0) (ly : 0x700000 ≤ y) (by' : y+16 ≤ MEMORY_BYTES)
    (tree : s.getMem 0x1008 = BitVec.ofNat 64 treeId)
    {v w : Node} (vl : Val s x v) (vr : Val s y w)
    {k j : Nat} (header : i ≠ 1 → s.getMem (BitVec.ofNat 64 (stateAddr i+16)) =
      packHdr0 0 KIND_H_HT layer j (k-1) 0 0) :
    ∃ t, Steps im s 16 16 t ∧ t.pc = (if i = 1 then exitPC else site+8) ∧
      RegsPreserved [.x5,.x6,.x7,.x28,.x29] s t ∧
      MemEqOutside [(0x1000,0x1008),(0x1010,0x1040)] s t ∧
      (i ≠ 1 → Packet t (wireHN layer treeId j (k-1) 0 v w)) := by
  have c0 : CodeAt im site [wCall] := by
    have h := CodeAt.sub cSite 0 1 (by simp); rwa [show BitVec.ofNat 64 (4*0) = 0#64 from rfl,BitVec.add_zero] at h
  have c1 : CodeAt im (site+4) [wBeq] := CodeAt.sub cSite 1 1 (by simp)
  have cb : CodeAt im sub (packetCode.take 13) := by
    have h := CodeAt.sub hc 0 13 (by decide); rwa [show BitVec.ofNat 64 (4*0) = 0#64 from rfl,BitVec.add_zero] at h
  have cr : CodeAt im (sub+52) [0x00028067#32] := CodeAt.sub hc 13 1 (by decide)
  obtain ⟨r0,p0,x5,g0,m0⟩ := jal_step c0 dec1 tgt1 s hp
  let s0 := (s.setReg .x5 (site+4)).setPC sub
  have n0 := node.keep g0 (by decide)
  have s0_9 : s0.getReg .x9 = BitVec.ofNat 64 (stateAddr i) := n0.row
  have s0_22 : s0.getReg .x22 = 0x1000#64 := (g0 _ (by decide)).trans base
  have s0_13 : s0.getReg .x13 = BitVec.ofNat 64 x := (g0 _ (by decide)).trans l
  have s0_14 : s0.getReg .x14 = BitVec.ofNat 64 y := (g0 _ (by decide)).trans r
  have r1 := symRun_reloc packBodyB rfl cb s0 p0 (by
    have hm : MEMORY_BYTES = 2^24 := rfl
    simp only [Result.obligs,packBodyB.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,s0_9,
      s0_22,s0_13,s0_14,stateAddr,accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    repeat' apply And.intro
    all_goals first | exact True.intro | omega | (intro h; have := congrArg BitVec.toNat h; simp at this; omega))
  let u := packBodyB.res.st.toState s0 (packBodyB.res.pc.eval s0 + (sub-4096#64))
  have pu : u.pc = sub+52 := bv_reloc_pc0 sub 52
  have g1 : RegsPreserved [.x6,.x7,.x28,.x29] s0 u := SymState.regsPreserved rfl s0 _
  have r2 := jalr0_step cr rfl u pu ((g1 _ (by decide)).trans x5) ev
  let u2 := u.setPC (site+4)
  have hf : fetch im u2 = some (.base (.BEQ .x8 .x6 boff)) :=
    (CodeAt.fetch_at c1 0 wBeq rfl u2 (by rw [show BitVec.ofNat 64 (4*0) = 0#64 from rfl,BitVec.add_zero]; rfl)).trans dec2
  let t := u2.setPC (if u2.getReg .x8 == u2.getReg .x6 then exitPC else site+8)
  have hs : ordinaryStep u2 (.base (.BEQ .x8 .x6 boff)) = some t := by
    have p2 : u2.pc = site+4 := rfl
    have p2' : site + 4 + 4 = site + 8 := by bv_omega
    by_cases c : (u2.getReg .x8 == u2.getReg .x6) = true
    · simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,t,p2,c,ite_true,tgt2]
    · simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,t,p2,c,ite_true,Bool.false_eq_true,ite_false,p2']
  have r3 : Steps im u2 1 1 t := Steps.step hf hs (Steps.refl _)
  have mem : MemEqOutside [(0x1000,0x1008),(0x1010,0x1040)] s t := by
    change MemEqOutside [(0x1000,0x1008),(0x1010,0x1040)] s u
    have hmem : MemEqOutside [(0x1000,0x1008),(0x1010,0x1040)] s0 u := by
      apply SymState.memEqOutside s0 _
      intro kv hkv a ha
      have h0 := ha (0x1000,0x1008) (by simp)
      have h1 := ha (0x1010,0x1040) (by simp)
      simp only [packBodyB.res,List.mem_cons,List.not_mem_nil,or_false] at hkv
      rcases hkv with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval,E.eval,s0_22] at this; omega)
    exact fun a ha => (hmem a ha).trans (m0 a)
  refine ⟨t,((r0.trans r1).trans r2).trans r3,?_,g0.trans g1 (by decide) (by decide),mem,?_⟩
  · have u8 : u2.getReg .x8 = BitVec.ofNat 64 i := (g1 _ (by decide)).trans n0.id
    have u6 : u2.getReg .x6 = 1#64 := rfl
    have eq : u2.getReg .x8 = u2.getReg .x6 ↔ i = 1 := by
      rw [u8,u6,← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega)]; rfl
    by_cases h1 : i = 1
    · simp only [t,eq.mpr h1,h1,beq_self_eq_true,ite_true]; rfl
    · simp only [t,mt eq.mp h1,h1,beq_iff_eq,ite_false]; rfl
  · intro hn
    have bw : u.getMem 4096#64 = s0.getMem (s0.getReg .x9 + 16#64) ∧
        u.getMem 4112#64 = s0.getMem (s0.getReg .x13) ∧
        u.getMem 4120#64 = s0.getMem (s0.getReg .x13+8#64) ∧
        u.getMem 4128#64 = s0.getMem (s0.getReg .x14) ∧
        u.getMem 4136#64 = s0.getMem (s0.getReg .x14+8#64) ∧
        u.getMem 4144#64 = 0 ∧ u.getMem 4152#64 = 0 := by
      simp [u,SymState.toState_getMem,packBodyB.res,memEval,Addr.eval,E.eval,BinOp.eval,s0_22]
    obtain ⟨w0,w2,w3,w4,w5,w6,w7⟩ := bw
    rw [s0_9,bv_ofNat_add (stateAddr i) 16,m0,header hn] at w0
    rw [s0_13,m0,vl.1] at w2
    rw [s0_13,bv_ofNat_add x 8,m0,vl.2.1] at w3
    rw [s0_14,m0,vr.1] at w4
    rw [s0_14,bv_ofNat_add y 8,m0,vr.2.1] at w5
    have mask : hiMaskOf [v,w] = 0 := by rw [hiMaskOf_pair,vl.2.2,vr.2.2]
    unfold wireHN wireCircuit; rw [mask]
    refine ⟨_,rfl,?_⟩
    intro n h; interval_cases n
    · exact w0
    · exact (mem 4104#64 (by decide)).trans tree
    exacts [w2,w3,w4,w5,w6,w7]

theorem hashRedSub_call {site sub exitPC : Word} {wCall wJump : BitVec 32} {off joff : BitVec 21}
    (cSite : CodeAt im site [wCall, wJump]) (dec1 : decodeInstruction wCall = some (.base (.JAL .x7 off)))
    (tgt1 : site + signExtend21 off = sub) (ev : (site+4) &&& ~~~1#64 = site+4)
    (dec2 : decodeInstruction wJump = some (.base (.JAL .x0 joff)))
    (tgt2 : site + 4 + signExtend21 joff = exitPC)
    (hc : CodeAt im sub hashRedSub) : HashG im site exitPC := by
  intro s hp base m q pkt
  have c0 : CodeAt im site [wCall] := by
    have h := CodeAt.sub cSite 0 1 (by simp); rwa [show BitVec.ofNat 64 (4*0) = 0#64 from rfl,BitVec.add_zero] at h
  have c1 : CodeAt im (site+4) [wJump] := CodeAt.sub cSite 1 1 (by simp)
  have hb : HashBlocks im (sub-320) :=
    ⟨by have h := CodeAt.sub hc 0 4 (by decide); rw [show BitVec.ofNat 64 (4*0) = 0#64 from rfl,BitVec.add_zero] at h; rwa [show sub-320+320 = sub by bv_omega],
     by have h := CodeAt.sub hc 4 1 (by decide); rwa [show sub-320+336 = sub+16 by bv_omega],
     by have h := CodeAt.sub hc 5 8 (by decide); rwa [show sub-320+340 = sub+20 by bv_omega]⟩
  have cr : CodeAt im (sub+52) [0x00038067#32] := CodeAt.sub hc 13 1 (by decide)
  obtain ⟨r0,p0,x7,g0,m0⟩ := jal_step c0 dec1 tgt1 s hp
  have p0' : ((s.setReg .x7 (site+4)).setPC sub).pc = sub - 320 + 320 := by rw [p0]; bv_omega
  have ha := hash_at hb _ p0' ((g0 _ (by decide)).trans base) ((g0 _ (by decide)).trans m) pkt
  rw [← bind_pure (hQuery q)]
  refine Amt.steps (k1 := 1) (K := 17) r0 le_rfl le_rfl (Amt.bind ha (by decide) ?_)
  rintro u ans cost calls hc' ⟨rfl,pu,lo,hi,gu,mu⟩
  have pu' : u.pc = sub+52 := pu.trans (by bv_omega)
  have r1 := jalr0_step cr rfl u pu' ((gu _ (by decide)).trans x7) ev
  have r2 := jal0_step c1 dec2 tgt2 (u.setPC (site+4)) rfl
  have gu' : RegsPreserved [.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14] s u :=
    g0.trans gu (by decide) (by decide)
  refine (Amt.steps (k1 := 2) (K := 0) (r1.trans r2) le_rfl le_rfl (Amt.pure ?_)).mono
    (by omega) (fun _ _ _ _ _ h => h)
  exact ⟨rfl,rfl,lo,hi,fun r hr => gu' r hr,fun a ha' => (mu a ha').trans (m0 a)⟩

theorem leaf_g_p6 (code : CodeAt im (pc+48) leafCodeP6) : LeafG im pc (pc+188) := by
  intro s hp i lf n treeId layer hi hl hn node base tree nonce ptr hdr a b c ha hb hd
  have hob : leafBlockP6.res.obligs s :=
    leaf_oblig s i (0xd4000+72*lf) hi node base ptr (by omega) (by omega) (by unfold MEMORY_BYTES; omega)
  have st := symRun_reloc leafBlockP6 rfl code s hp hob
  let z := leafBlockP6.res.pc.eval s + (pc+48-4096#64)
  have mem : MemEqOutside [(0x1000,0x1008),(0x1010,0x1040)] s (leafBlockP6.res.st.toState s z) :=
    leaf_mem s z base
  refine ⟨leafBlockP6.res.st.toState s z,st,bv_reloc_off pc 48 4236 188 rfl,
    (congrArg (· + 1#64) nonce).trans (bv_ofNat_add n 1),rfl,
    SymState.regsPreserved rfl s _,mem,?_⟩
  obtain ⟨w0,w2,w3,w4,w5,w6,w7⟩ := leaf_words s z base
  obtain ⟨a0,a1,a2⟩ := ha; obtain ⟨b0,b1,b2⟩ := hb; obtain ⟨c0,c1,c2⟩ := hd
  rw [BitVec.add_assoc] at b1 b2 c1 c2
  change s.getMem (s.getReg .x7+40#64) = _ at b2
  change s.getMem (s.getReg .x7+64#64) = _ at c2
  rw [node.row,bv_ofNat_add (stateAddr i) 16,hdr,nonce,a2,b2,c2,
    BitVec.or_assoc (Z.leafHdr layer lf ||| _),BitVec.or_assoc (Z.leafHdr layer lf ||| _),
    leaf_mask,BitVec.or_assoc,BitVec.or_comm (BitVec.ofNat 64 n <<< 33),← BitVec.or_assoc,
    Z.header3 layer.isLt (by omega) hn] at w0
  unfold Fold.wireFoldLeaf wireCircuit
  refine ⟨_,rfl,?_⟩
  intro j hj; interval_cases j
  · exact w0
  · exact (mem 4104#64 (by decide)).trans tree
  exacts [w2.trans a0,w3.trans a1,w4.trans b0,w5.trans b1,w6.trans c0,w7.trans c1]

structure Ready (s : MachineState) (tip : Bool) (n : Nat) (e : PEnt) : Prop where
  valid : InMerkle e.v
  top : nodeHiBit e.v = 0
  low : s.getReg .x13 = nodeLo0 e.v
  high : s.getReg .x14 = nodeLo1 e.v
  left : s.getReg .x24 = BitVec.ofNat 64 (record tip n e).li
  right : s.getReg .x25 = BitVec.ofNat 64 (record tip n e).ri
  tags : (record tip n e).li < 65536 ∧ (record tip n e).ri < 65536

def askClob : List Reg := [.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x24,.x25,.x28,.x29,.x30,.x31]

def askRange : List (Nat × Nat) := [(0x1000,0x1008),(0x1010,0x1060)]

theorem tip_run (hc : WalkW im pc ra xp) (s : MachineState) (hp : s.pc = pc+48)
    {d : WalkPlan} {ends : List (List Node)} {i k x cap n : Nat}
    (rows : Rows d s ends (.tip cap) i k x)
    (ht : k = 0 ∨ k = 1 ∧ htDeep d.layer ≤ 2*x) (hn : n < 128)
    (node : Here s i) (base : s.getReg .x22 = 0x1000) (m : s.getReg .x23 = 135)
    (tree : s.getMem 0x1008 = BitVec.ofNat 64 d.tree)
    (nonce : s.getReg .x6 = BitVec.ofNat 64 n)
    (ptr : s.getReg .x7 = s.getMem (BitVec.ofNat 64 (stateAddr i+40))) :
    Amt im s (tipP (htCtx d.layer d.tree ends) k x n) 46 fun t e _ calls =>
      calls = 1 ∧ t.pc = pc+372 ∧ Ready t true n e ∧
      RegsPreserved askClob s t ∧ MemEqOutside askRange s t := by
  have bounds := d.bounds
  let lf := leafAtIdx d.layer k x
  obtain ⟨_,hi,_,hl,hdr,addr,len,nds⟩ := rows
  rw [addr] at ptr
  have ends3 : ∃ a b c, ends.getD lf [] = [a,b,c] := by
    change (ends.getD lf []).length = 3 at len
    generalize ends.getD lf [] = es at len ⊢
    obtain ⟨a,es,rfl⟩ := List.exists_cons_of_ne_nil (show es ≠ [] by intro e; simp [e] at len)
    obtain ⟨b,es,rfl⟩ := List.exists_cons_of_ne_nil (show es ≠ [] by intro e; simp [e] at len)
    obtain ⟨c,es,rfl⟩ := List.exists_cons_of_ne_nil (show es ≠ [] by intro e; simp [e] at len)
    simp at len
    exact ⟨a,b,c,by rw [len]⟩
  obtain ⟨a,b,c,h3⟩ := ends3
  unfold lf at h3
  rw [h3] at nds
  obtain ⟨_,_,_,hleaf,_,hhash⟩ := hc.core
  obtain ⟨u,ru,pu,lu,rr,gu,mu,pkt⟩ := hleaf (layer := d.layer) (lf := lf) s hp (by omega) (by omega) hn node base tree nonce ptr hdr
    a b c (by rw [ptr]; exact nds 0 (by decide))
    (by rw [ptr,bv_ofNat_add _ 24]; exact nds 1 (by decide))
    (by rw [ptr,bv_ofNat_add _ 48]; exact nds 2 (by decide))
  have p := hhash u pu ((gu _ (by decide)).trans base) ((gu _ (by decide)).trans m) pkt
  simp only [tipP,htCtx,if_pos ht,h3,pure_bind]
  refine Amt.steps (k1 := 28) (K := 18) ru le_rfl le_rfl (Amt.bind p le_rfl ?_)
  rintro t ans cost calls _ ⟨rfl,pt,lo,high,gt,mt⟩
  have valid := inMerkle_merkleNodeOf ans
  refine Amt.pure ⟨rfl,pt,⟨valid,merkle_hiBit_zero valid,lo,high,(gt _ (by decide)).trans lu,
    (gt _ (by decide)).trans rr,by simp [record]; omega⟩,
    gu.trans gt (by decide) (by decide),?_⟩
  intro a ha
  rw [mt,mu]
  all_goals
    simp only [askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at ha ⊢
    omega

theorem TreeAt.saved {d : WalkPlan} {s : MachineState} {ends : List (List Node)}
    {t : Tr} {i k x : Nat} {st : PSt} (rows : Rows d s ends t i k x)
    (at' : TreeAt d s t i st) (ev : Even t st) :
    countAt s (stateAddr i) = st.es.length ∧ st.es.length ≤ d.capacity i ∧
    ∃ tip, Saved s (d.entry i) tip st.es := by
  cases t <;> cases st
  · exact ⟨at'.1,rows.2.2.1.symm ▸ ev,true,at'.2⟩
  · exact at'.elim
  · exact at'.elim
  · exact ⟨at'.1,rows.2.2.1.symm ▸ ev.1,false,at'.2.1⟩

theorem WalkPlan.slab {d : WalkPlan} (h : d.Valid) {i j : Nat} (il : 2 ≤ i)
    (ih : i < 2*d.width) (lt : j < d.capacity i) :
    let a := d.entry i+24*j
    a%8 = 0 ∧ 0x700000 ≤ a ∧ a+16 ≤ MEMORY_BYTES := by
  have bounds := d.bounds
  intro a
  obtain ⟨al,lo,_⟩ := h.1 i il ih
  have up := WalkPlan.entry_room h il ih
  have z := (WalkPlan.bucket_room h (i := 1) le_rfl (by omega)).2
  unfold a MEMORY_BYTES; omega

theorem Cursor.frameHash {u t : MachineState} {d : WalkPlan} {i st : Nat} {q : List (Nat × Nat)}
    (cq : Cursor d u i st q) (h : d.Valid) (il : 1 ≤ i) (ih : i < d.width)
    (same : ∀ j, 0x40000 ≤ j → j < 2^64 →
      t.getMem (BitVec.ofNat 64 j) = u.getMem (BitVec.ofNat 64 j)) : Cursor d t i st q := by
  have bounds := d.bounds
  obtain ⟨sel,xs,hd',ch,eq⟩ := cq
  refine ⟨by rw [same _ (by unfold stateAddr; omega) (by unfold stateAddr; omega),sel],
    xs,by rw [same _ (by unfold stateAddr; omega) (by unfold stateAddr; omega),hd'],
    Chain.congr ?_ ch,eq⟩
  intro j hj
  have hj' : j < 2^32 := by
    cases xs with
    | nil => simp at hj
    | cons y ys =>
      rcases List.mem_cons.mp hj with e|e
      · subst j
        rw [hd1] at hd'
        omega
      · have := Z.chain_lt ch j e; omega
  have lo := (h.1 (2*i+st%2) (by omega) (by omega)).2.1
  have up := WalkPlan.entry_room h (i := 2*i+st%2) (by omega) (by omega)
  have z := (WalkPlan.bucket_room h (i := 1) le_rfl (by omega)).2
  unfold fld lw
  rw [same _ (by omega) (by omega)]

def takeRange (i : Nat) : List (Nat × Nat) :=
  [(stateAddr i+32,stateAddr i+40),(0x1000,0x1008),(0x1010,0x1040)]

private theorem take_core {pktPC hashPC : Word} (hpair : PairG im pc pktPC) (hpkt : PktG im pc pktPC hashPC)
    (s : MachineState) (hp : s.pc = pc+160)
    {d : WalkPlan} {ends : List (List Node)} (h : d.Valid) (hd : WalkPlan.Descriptors d s ends)
    {i k x m cap st : Nat} {tl tr : Tr} {l r : PSt} {es : List PEnt}
    {p : Nat × Nat} {q : List (Nat × Nat)}
    (rows : Rows d s ends (.join m cap tl tr) i k x)
    (at' : TreeAt d s (.join m cap tl tr) i (.join es l r st (p::q)))
    (ev : Even (.join m cap tl tr) (.join es l r st (p::q)))
    (lt : p.1 < l.es.length ∧ p.2 < r.es.length)
    (hk : k ≤ 10) (hx : x < 4096) (node : Here s i)
    (base : s.getReg .x22 = 0x1000) (tree : s.getMem 0x1008 = BitVec.ofNat 64 d.tree)
    (head : (s.getReg .x6).toNat = headAt s i) :
    ∃ t n, n ≤ 43 ∧ Steps im s n n t ∧ t.pc = (if i = 1 then pc+580 else hashPC) ∧
      t.getReg .x24 = BitVec.ofNat 64 (p.1+1) ∧ t.getReg .x25 = BitVec.ofNat 64 (p.2+1) ∧
      RegsPreserved askClob s t ∧ MemEqOutside (takeRange i) s t ∧ Cursor d t i st q ∧
      (i ≠ 1 → Packet t (wireHN d.layer d.tree x (k-1) 0 (l.at' p.1) (r.at' p.2))) := by
  have bounds := d.bounds
  obtain ⟨il,ih,_,_,_,_,hdr,rl,rr⟩ := rows
  obtain ⟨_,_,cur,_,al,ar⟩ := at'
  obtain ⟨_,ll,lr,el,er⟩ := ev
  obtain ⟨cl,bl,flagL,sl⟩ := al.saved rl el
  obtain ⟨cr,br,flagR,sr⟩ := ar.saved rr er
  obtain ⟨u,n,hn,ru,pu,a,b,pl,pr,gu,mu,cq⟩ :=
    hpair s hp h hd il ih node cur head (cl.trans ll) (cr.trans lr) ll lr sl sr bl br lt
  have hm : MEMORY_BYTES = 2^24 := rfl
  obtain ⟨ax,lx,bx⟩ := WalkPlan.slab h (by omega) (by omega) (lt.1.trans_le bl)
  obtain ⟨ay,ly,by'⟩ := WalkPlan.slab h (by omega) (by omega) (lt.2.trans_le br)
  have read (j : Nat) (hj : j < MEMORY_BYTES) (outside : j < stateAddr i+32 ∨ stateAddr i+40 ≤ j) :
      u.getMem (BitVec.ofNat 64 j) = s.getMem (BitVec.ofNat 64 j) :=
    Z.outN mu hj (by simpa using outside)
  have val {j : Nat} {v : Node} (lo : 0x700000 ≤ j) (up : j+16 ≤ MEMORY_BYTES) (z : Val s j v) :
      Val u j v :=
    ⟨(read _ (by omega) (by unfold stateAddr; omega)).trans z.1,
     (read _ (by omega) (by unfold stateAddr; omega)).trans z.2.1,z.2.2⟩
  have word : i ≠ 1 → u.getMem (BitVec.ofNat 64 (stateAddr i+16)) =
      packHdr0 0 KIND_H_HT d.layer x (k-1) 0 0 := by
    intro ne
    rw [read _ (by unfold stateAddr; omega) (by omega),hdr ne]
    simp [packHdr0,KIND_H_HT,Nat.mod_eq_of_lt (show d.layer.val < 16 by omega),Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt (show k-1 < 32 by omega)]
  have tree' : u.getMem 0x1008 = BitVec.ofNat 64 d.tree :=
    (read 0x1008 (by decide) (by unfold stateAddr; omega)).trans tree
  obtain ⟨t,m',hm',rt,pt,gt,mt,pkt⟩ := hpkt u pu (by omega) (node.keep gu (by decide))
    ((gu _ (by decide)).trans base) pl pr ax lx bx ay ly by' tree'
    (val lx bx (sl.val lt.1)) (val ly by' (sr.val lt.2)) word
  refine ⟨t,n+m',by omega,ru.trans rt,pt,(gt _ (by decide)).trans a,(gt _ (by decide)).trans b,
    gu.trans gt (by decide) (by decide),?_,?_,pkt⟩
  · intro j hj
    rw [mt,mu]
    all_goals
      simp only [takeRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at hj ⊢
      omega
  · apply cq.frameHash h il ih
    intro j lo up
    apply mt
    rw [bv_ofNat_toNat_of_lt up]
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega

theorem take_runW (hc : WalkW im pc ra xp) (s : MachineState) (hp : s.pc = pc+160)
    {d : WalkPlan} {ends : List (List Node)} (h : d.Valid) (hd : WalkPlan.Descriptors d s ends)
    {i k x m cap st : Nat} {tl tr : Tr} {l r : PSt} {es : List PEnt}
    {p : Nat × Nat} {q : List (Nat × Nat)}
    (rows : Rows d s ends (.join m cap tl tr) i k x)
    (at' : TreeAt d s (.join m cap tl tr) i (.join es l r st (p::q)))
    (ev : Even (.join m cap tl tr) (.join es l r st (p::q)))
    (lt : p.1 < l.es.length ∧ p.2 < r.es.length)
    (hk : k ≤ 10) (hx : x < 4096) (node : Here s i)
    (base : s.getReg .x22 = 0x1000) (tree : s.getMem 0x1008 = BitVec.ofNat 64 d.tree)
    (head : (s.getReg .x6).toNat = headAt s i) :
    ∃ t n, n ≤ 43 ∧ Steps im s n n t ∧ t.pc = (if i = 1 then pc+580 else t.pc) ∧
      t.getReg .x24 = BitVec.ofNat 64 (p.1+1) ∧ t.getReg .x25 = BitVec.ofNat 64 (p.2+1) ∧
      RegsPreserved askClob s t ∧ MemEqOutside (takeRange i) s t ∧ Cursor d t i st q ∧
      (i ≠ 1 → Packet t (wireHN d.layer d.tree x (k-1) 0 (l.at' p.1) (r.at' p.2))) := by
  obtain ⟨_,_,hpair,_,hpkt,_⟩ := hc.core
  obtain ⟨t,n,hn,run,pt,rest⟩ := take_core hpair hpkt s hp h hd rows at' ev lt hk hx node base tree head
  refine ⟨t,n,hn,run,?_,rest⟩
  split <;> simp_all

/-- Yukon K18 L1: `take_runW` for the walk's code (kept name). -/
theorem take_run (hc : CodeAt im pc walkBody) (s : MachineState) (hp : s.pc = pc+160)
    {d : WalkPlan} {ends : List (List Node)} (h : d.Valid) (hd : WalkPlan.Descriptors d s ends)
    {i k x m cap st : Nat} {tl tr : Tr} {l r : PSt} {es : List PEnt}
    {p : Nat × Nat} {q : List (Nat × Nat)}
    (rows : Rows d s ends (.join m cap tl tr) i k x)
    (at' : TreeAt d s (.join m cap tl tr) i (.join es l r st (p::q)))
    (ev : Even (.join m cap tl tr) (.join es l r st (p::q)))
    (lt : p.1 < l.es.length ∧ p.2 < r.es.length)
    (hk : k ≤ 10) (hx : x < 4096) (node : Here s i)
    (base : s.getReg .x22 = 0x1000) (tree : s.getMem 0x1008 = BitVec.ofNat 64 d.tree)
    (head : (s.getReg .x6).toNat = headAt s i) :
    ∃ t n, n ≤ 43 ∧ Steps im s n n t ∧ t.pc = (if i = 1 then pc+580 else pc+320) ∧
      t.getReg .x24 = BitVec.ofNat 64 (p.1+1) ∧ t.getReg .x25 = BitVec.ofNat 64 (p.2+1) ∧
      RegsPreserved askClob s t ∧ MemEqOutside (takeRange i) s t ∧ Cursor d t i st q ∧
      (i ≠ 1 → Packet t (wireHN d.layer d.tree x (k-1) 0 (l.at' p.1) (r.at' p.2))) :=
  have q := walk_queue hc
  take_core (pair_g_inline ⟨q.look,q.down,q.gate,q.select,q.left,q.right,q.ptr,q.flip,pop_w q.pop⟩)
    (packet_g_inline (CodeAt.sub hc 66 14 (by decide))) s hp h hd rows at' ev lt hk hx node base tree head

def joinRange (i : Nat) := (stateAddr i+32,stateAddr i+40) :: askRange

theorem join_run (hc : WalkW im pc ra xp) (s : MachineState) (hp : s.pc = pc+160)
    {d : WalkPlan} {ends : List (List Node)} (h : d.Valid) (hd : WalkPlan.Descriptors d s ends)
    {i k x m cap st : Nat} {tl tr : Tr} {l r : PSt} {es : List PEnt}
    {p : Nat × Nat} {q : List (Nat × Nat)}
    (rows : Rows d s ends (.join m cap tl tr) i k x)
    (at' : TreeAt d s (.join m cap tl tr) i (.join es l r st (p::q)))
    (ev : Even (.join m cap tl tr) (.join es l r st (p::q)))
    (lt : p.1 < l.es.length ∧ p.2 < r.es.length)
    (hk : k ≤ 10) (hx : x < 4096) (ne : i ≠ 1)
    (ht : ¬ (k = 0 ∨ k = 1 ∧ htDeep d.layer ≤ 2*x))
    (node : Here s i) (base : s.getReg .x22 = 0x1000) (m135 : s.getReg .x23 = 135)
    (tree : s.getMem 0x1008 = BitVec.ofNat 64 d.tree) (head : (s.getReg .x6).toNat = headAt s i) :
    Amt im s (askP (htCtx d.layer d.tree ends) k x l r p) 61 fun t e _ calls =>
      calls = 1 ∧ t.pc = pc+372 ∧ Ready t false es.length e ∧ e.li = p.1 ∧ e.ri = p.2 ∧
      RegsPreserved askClob s t ∧ MemEqOutside (joinRange i) s t ∧ Cursor d t i st q := by
  obtain ⟨_,_,hpair,_,hpkt,hhash⟩ := hc.core
  obtain ⟨u,n,hn,ru,pu,a,b,gu,mu,cq,pkt⟩ :=
    take_core hpair hpkt s hp h hd rows at' ev lt hk hx node base tree head
  rw [if_neg ne] at pu
  have z := hhash u pu ((gu _ (by decide)).trans base) ((gu _ (by decide)).trans m135) (pkt ne)
  obtain ⟨il,ih,_,_,_,_,_,rl,rr⟩ := rows
  obtain ⟨_,_,_,_,al,ar⟩ := at'
  obtain ⟨_,_,_,el,er⟩ := ev
  have tagL := (al.saved rl el).2.1.trans_lt (h.1 _ (by omega) (by omega)).2.2.2.1
  have tagR := (ar.saved rr er).2.1.trans_lt (h.1 _ (by omega) (by omega)).2.2.2.1
  simp only [askP,htCtx,if_neg ht,pure_bind]
  refine Amt.steps (k1 := 43) (K := 18) ru hn hn (Amt.bind z le_rfl ?_)
  rintro t ans cost calls _ ⟨rfl,pt,lo,high,gt,mt⟩
  have valid := inMerkle_merkleNodeOf ans
  refine Amt.pure ⟨rfl,pt,⟨valid,merkle_hiBit_zero valid,lo,high,(gt _ (by decide)).trans a,
    (gt _ (by decide)).trans b,by simp [record]; omega⟩,rfl,rfl,
    gu.trans gt (by decide) (by decide),?_,?_⟩
  · intro j hj
    rw [mt,mu]
    all_goals
      simp only [joinRange,takeRange,askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true] at hj ⊢
      omega
  · apply cq.frameHash h il ih
    intro j lo up
    apply mt
    rw [bv_ofNat_toNat_of_lt up]
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega

def Located (layer : Fin 4) (t : Tr) (i k x : Nat) : Prop :=
  k ≤ 10 ∧ x < i ∧ ∃ depth, t = shape layer (htDeep layer) k depth x

theorem located_top : Located 3 (htShape 3) 1 9 0 :=
  ⟨by decide,by decide,0,rfl⟩

variable {layer : Fin 4}

theorem Located.tip {i k x n : Nat} (a : Located layer (.tip n) i k x) :
    n = mNonce layer ∧ (k = 0 ∨ k = 1 ∧ htDeep layer ≤ 2*x) := by
  obtain ⟨_,_,depth,e⟩ := a
  cases k with
  | zero =>
    simp [shape,show layer.val ≠ 4 by omega] at e
    exact ⟨e,Or.inl rfl⟩
  | succ k =>
    rw [shape] at e
    split at e
    · rename_i h
      exact ⟨Tr.tip.inj e,Or.inr ⟨by omega,h.2.2⟩⟩
    · contradiction

theorem Located.join {i k x m n : Nat} {l r : Tr} (a : Located layer (.join m n l r) i k x) :
    0 < k ∧ ¬ (k = 0 ∨ k = 1 ∧ htDeep layer ≤ 2*x) ∧
    Located layer l (2*i) (k-1) (2*x) ∧ Located layer r (2*i+1) (k-1) (2*x+1) := by
  obtain ⟨hk,hx,depth,e⟩ := a
  cases k with
  | zero => simp [shape,show layer.val ≠ 4 by omega] at e
  | succ k =>
    rw [shape] at e
    split at e
    · contradiction
    · rename_i h
      have : layer.val ≠ 4 := by omega
      obtain ⟨_,_,ll,rr⟩ := Tr.join.inj e
      exact ⟨by omega,by omega,⟨by omega,by omega,depth+1,ll⟩,by omega,by omega,depth+1,rr⟩

theorem Located.failure {t : Tr} {i k x : Nat} (a : Located layer t i k x) :
    Z.fz t ≤ 27*k+6 := by
  induction t generalizing i k x with
  | tip => simp [Z.fz]
  | join m n l r hl hr =>
    obtain ⟨hk,_,al,ar⟩ := a.join
    have := hl al
    have := hr ar
    rw [Z.fz]; omega

def Indexed : PSt → Prop
  | .tip _ => True
  | .join es l r _ q =>
    (∀ p ∈ q, p.1 < l.es.length ∧ p.2 < r.es.length) ∧
    (∀ e ∈ es, e.li < l.es.length ∧ e.ri < r.es.length) ∧ Indexed l ∧ Indexed r

theorem indexed_init (t : Tr) : Indexed (PSt.init t) := by
  induction t <;> simp [PSt.init,Indexed, *]

theorem Indexed.pop {es : List PEnt} {l r : PSt} {st : Nat} {p : Nat × Nat} {q : List (Nat × Nat)}
    (z : Indexed (.join es l r st (p::q))) (e : PEnt) (a : e.li = p.1) (b : e.ri = p.2) :
    Indexed (.join (es++[e]) l r st q) := by
  obtain ⟨valid,old,hl,hr⟩ := z
  refine ⟨fun j hj => valid j (List.mem_cons_of_mem _ hj),?_,hl,hr⟩
  intro j hj
  rcases List.mem_append.mp hj with h|h
  · exact old j h
  · rw [List.mem_singleton.mp h,a,b]
    exact valid p List.mem_cons_self

theorem Indexed.newPairs {es : List PEnt} {l r : PSt} {st m : Nat}
    (old : ∀ e ∈ es, e.li < l.es.length ∧ e.ri < r.es.length)
    (hl : Indexed l) (hr : Indexed r) :
    Indexed (.join es l r (st+1) (newP m l.es r.es st)) :=
  ⟨fun _ h => newP_lt h,old,hl,hr⟩

structure Unchanged (d : WalkPlan) (s t : MachineState) (i : Nat) : Prop where
  selector : extractWord32 (t.getMem (BitVec.ofNat 64 (stateAddr i+24))) 1 =
    extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr i+24))) 1
  head : t.getMem (BitVec.ofNat 64 (stateAddr i+32)) =
    s.getMem (BitVec.ofNat 64 (stateAddr i+32))
  buckets : Eqr s t (d.bucket i) (d.bucket i+8*d.modulus i)
  child : ∀ j, 2*i ≤ j → j ≤ 2*i+1 →
    countAt t (stateAddr j) = countAt s (stateAddr j) ∧
    Eqr s t (d.entry j) (d.entry j+24*d.capacity j)

def Outside (d : WalkPlan) (s t : MachineState) (i : Nat) : Prop :=
  ∀ j, 1 ≤ j → j < d.width → ¬ Sub i j → Unchanged d s t j

variable {d : WalkPlan} {s t u : MachineState} {i : Nat}

theorem Unchanged.trans (a : Unchanged d s t i) (b : Unchanged d t u i) :
    Unchanged d s u i :=
  ⟨b.selector.trans a.selector,b.head.trans a.head,
    fun j l h => (b.buckets j l h).trans (a.buckets j l h),fun j l h =>
      ⟨(b.child j l h).1.trans (a.child j l h).1,fun p lo hi =>
        ((b.child j l h).2 p lo hi).trans ((a.child j l h).2 p lo hi)⟩⟩

theorem Outside.trans (a : Outside d s t i) (b : Outside d t u i) : Outside d s u i :=
  fun j l h z => (a j l h z).trans (b j l h z)

theorem Outside.up {e : Nat} (a : Outside d s t (2*i+e)) (he : e < 2) : Outside d s t i :=
  fun j l h z => a j l h fun sub => z (sub.upZ he)

theorem Unchanged.cursor {st : Nat} {l r : PSt} {q : List (Nat × Nat)}
    (g : Unchanged d s t i) (lc : l.es.length ≤ d.capacity (2*i))
    (rc : r.es.length ≤ d.capacity (2*i+1))
    (valid : ∀ p ∈ q, p.1 < l.es.length ∧ p.2 < r.es.length)
    (cur : Cursor d s i st q) : Cursor d t i st q := by
  obtain ⟨sel,xs,hd,ch,eq⟩ := cur
  refine ⟨by rw [g.selector,sel],xs,by rw [g.head,hd],Chain.congr ?_ ch,eq⟩
  intro j hj
  rw [eq] at valid
  have v := valid _ (List.mem_map_of_mem (f := fun k =>
    if (st+1)%2 = 0 then ((st-1)/2,k) else (k,(st-1)/2)) hj)
  apply fld_congr (g.child (2*i+st%2) (by omega) (by omega)).2
  rcases Nat.mod_two_eq_zero_or_one st with e|e
  · rw [e,Nat.add_zero]
    rw [if_neg (by omega)] at v
    exact v.1.trans_le lc
  · rw [e]
    rw [if_pos (by omega)] at v
    exact v.2.trans_le rc

theorem Unchanged.children {l r : PSt} {m : Nat} (g : Unchanged d s t i)
    (h : d.Valid) (il : 1 ≤ i) (ih : i < d.width) (hm : d.modulus i = m)
    (lc : l.es.length ≤ d.capacity (2*i)) (rc : r.es.length ≤ d.capacity (2*i+1))
    (q : Children d s i m l r) : Children d t i m l r := by
  have bounds := d.bounds
  subst m
  have hz : MEMORY_BYTES = 2^24 := rfl
  have ba := (h.2 i il ih).1
  obtain ⟨lo,up⟩ := WalkPlan.bucket_room h il ih
  have bl := WalkPlan.entry_room h (i := 2*i) (by omega) (by omega)
  have br := WalkPlan.entry_room h (i := 2*i+1) (by omega) (by omega)
  refine ⟨q.1.stage ba (by omega) (by decide) (by omega) ?_,
          q.2.stage ba (by omega) (by decide) (by omega) ?_⟩
  · rintro a (⟨a1,a2⟩|⟨a1,a2⟩)
    · exact (g.child _ le_rfl (by omega)).2 a a1 (by omega)
    · exact g.buckets a a1 a2
  · rintro a (⟨a1,a2⟩|⟨a1,a2⟩)
    · exact (g.child _ (by omega) le_rfl).2 a a1 (by omega)
    · exact g.buckets a a1 a2

def Below (d : WalkPlan) (s t : MachineState) (i : Nat) : Prop :=
  ∀ j, Sub i j → j < d.width → Unchanged d s t j

theorem Saved.frame {tip : Bool} {es : List PEnt} (a : Saved s (d.entry i) tip es)
    (le : es.length ≤ d.capacity i) (g : Eqr s t (d.entry i) (d.entry i+24*d.capacity i)) :
    Saved t (d.entry i) tip es :=
  (payload_of_mem g).entries (by simpa using le) a

theorem TreeAt.frame {ends : List (List Node)} {tr : Tr} {k x : Nat} {st : PSt}
    (a : TreeAt d s tr i st) (h : d.Valid) (rows : Rows d s ends tr i k x)
    (ev : Even tr st) (idx : Indexed st) (g : Below d s t i)
    (cnt : countAt t (stateAddr i) = countAt s (stateAddr i))
    (slab : Eqr s t (d.entry i) (d.entry i+24*d.capacity i)) :
    TreeAt d t tr i st := by
  induction tr generalizing i st k x with
  | tip n =>
    cases st with
    | join => exact a.elim
    | tip es =>
      have le := (a.saved rows ev).2.1
      exact ⟨cnt.trans a.1,a.2.frame le slab⟩
  | join m n l r hl hr =>
    cases st with
    | tip => exact a.elim
    | join es u v step q =>
      have le := (a.saved rows ev).2.1
      obtain ⟨il,ih,_,mod,_,_,_,rl,rr⟩ := rows
      obtain ⟨c,rec',cur,ch,al,ar⟩ := a
      obtain ⟨_,_,_,el,er⟩ := ev
      obtain ⟨ok,_,xl,xr⟩ := idx
      have lc := (al.saved rl el).2.1
      have rc := (ar.saved rr er).2.1
      have gi := g i (Sub.reflZ i) ih
      have gl := gi.child (2*i) le_rfl (by omega)
      have gr := gi.child (2*i+1) (by omega) le_rfl
      exact ⟨cnt.trans c,rec'.frame le slab,gi.cursor lc rc ok cur,gi.children h il ih mod lc rc ch,
        hl al rl el xl (fun j sub => g j (Sub.upZ (e := 0) (by decide) sub)) gl.1 gl.2,
        hr ar rr er xr (fun j sub => g j (Sub.upZ (e := 1) (by decide) sub)) gr.1 gr.2⟩

structure Fixed (d : WalkPlan) (s t : MachineState) : Prop where
  root : countAt t (stateAddr 1) = countAt s (stateAddr 1)
  row : ∀ j < 2*d.width, ∀ off < 64, off < 24 ∨ 40 ≤ off →
    t.getMem (BitVec.ofNat 64 (stateAddr j+off)) = s.getMem (BitVec.ofNat 64 (stateAddr j+off))
  tree : t.getMem 0x1008 = s.getMem 0x1008
  mem : MemEqOutside [(0x1000,0x1060),(0x40000,d.rowEnd),(0x700000,d.limit)] s t
  regs : ∀ r ∈ [Reg.x1,.x2,.x18,.x22,.x23], t.getReg r = s.getReg r

theorem Fixed.trans (a : Fixed d s t) (b : Fixed d t u) : Fixed d s u :=
  ⟨b.root.trans a.root,fun j hj k hk g => (b.row j hj k hk g).trans (a.row j hj k hk g),
    b.tree.trans a.tree,fun p hp => (b.mem p hp).trans (a.mem p hp),
    fun r hr => (b.regs r hr).trans (a.regs r hr)⟩

structure RowFrame (d : WalkPlan) (s t : MachineState) : Prop where
  row : ∀ j < 2*d.width, ∀ off < 64, off < 24 ∨ 40 ≤ off →
    t.getMem (BitVec.ofNat 64 (stateAddr j+off)) = s.getMem (BitVec.ofNat 64 (stateAddr j+off))
  read : ∀ z, 0xd4000 ≤ z → z < 0x100000 →
    t.getMem (BitVec.ofNat 64 z) = s.getMem (BitVec.ofNat 64 z)

theorem Fixed.inputs (f : Fixed d s t) : RowFrame d s t := by
  refine ⟨f.row,?_⟩
  intro z lo up
  have bounds := d.bounds
  apply f.mem
  rw [bv_ofNat_toNat_of_lt (by omega)]
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  omega

theorem RowFrame.rows (f : RowFrame d s t) {ends : List (List Node)} {tr : Tr} {k x : Nat}
    (a : Rows d s ends tr i k x) : Rows d t ends tr i k x := by
  have bounds := d.bounds
  induction tr generalizing i k x with
  | tip n =>
    obtain ⟨il,ih,cap,lf,hdr,ptr,len,nds⟩ := a
    refine ⟨il,ih,cap,lf,(f.row i ih 16 (by decide) (by decide)).trans hdr,
      (f.row i ih 40 (by decide) (by decide)).trans ptr,len,?_⟩
    intro j hj
    have g := nds j hj
    have read := f.read
    unfold NodeAt at g ⊢
    rw [bv_ofNat_add _ 8,bv_ofNat_add _ 16] at g ⊢
    rw [read _ (by omega) (by omega),read _ (by omega) (by omega),read _ (by omega) (by omega)]
    exact g
  | join m n l r hl hr =>
    obtain ⟨il,ih,cap,mod,row,z,hdr,rl,rr⟩ := a
    have g := f.row i (by omega)
    exact ⟨il,ih,cap,mod,⟨row.align,row.bound,by rw [show t.getMem (BitVec.ofNat 64 (stateAddr i)) = _ from g 0 (by decide) (by decide)]; exact row.modulus,
      by rw [g 8 (by decide) (by decide)]; exact row.buckets,
      by rw [g 48 (by decide) (by decide)]; exact row.radix⟩,
      (g 40 (by decide) (by decide)).trans z,fun h => (g 16 (by decide) (by decide)).trans (hdr h),
      hl rl,hr rr⟩

theorem RowFrame.descriptors (f : RowFrame d s t) {ends : List (List Node)}
    (a : WalkPlan.Descriptors d s ends) : WalkPlan.Descriptors d t ends := by
  refine ⟨f.rows a.1,fun j lo hi => ?_⟩
  have z : t.getMem (BitVec.ofNat 64 (stateAddr j)) = s.getMem (BitVec.ofNat 64 (stateAddr j)) :=
    f.row j hi 0 (by decide) (by decide)
  rw [z,f.row j hi 8 (by decide) (by decide)]
  exact a.2 j lo hi

theorem Fixed.rows (f : Fixed d s t) {ends : List (List Node)} {tr : Tr} {k x : Nat}
    (a : Rows d s ends tr i k x) : Rows d t ends tr i k x :=
  f.inputs.rows a

theorem Fixed.descriptors (f : Fixed d s t) {ends : List (List Node)}
    (a : WalkPlan.Descriptors d s ends) : WalkPlan.Descriptors d t ends :=
  f.inputs.descriptors a

theorem WalkPlan.slab_before (h : d.Valid) {j : Nat} (il : 2 ≤ i) (ij : i < j) (jh : j < 2*d.width) :
    d.entry i+24*d.capacity i ≤ d.entry j := by
  induction j,ij using Nat.le_induction with
  | base => simpa [show i ≠ (2*d.width-1) by omega] using (h.1 i il (by omega)).2.2.2.2
  | succ j le ih =>
    have step := (h.1 j (by omega) (by omega)).2.2.2.2
    rw [if_neg (by omega)] at step
    exact (ih (by omega)).trans ((Nat.le_add_right ..).trans step)

theorem WalkPlan.buckets_before (h : d.Valid) {j : Nat} (il : 1 ≤ i) (ij : i < j) (jh : j < d.width) :
    d.bucket i+8*d.modulus i ≤ d.bucket j := by
  induction j,ij using Nat.le_induction with
  | base => simpa [show i ≠ (d.width-1) by omega] using (h.2 i il (by omega)).2.2.2
  | succ j le ih =>
    have step := (h.2 j (by omega) (by omega)).2.2.2
    rw [if_neg (by omega)] at step
    exact (ih (by omega)).trans ((Nat.le_add_right ..).trans step)

def putRange (d : WalkPlan) (i j n : Nat) : List (Nat × Nat) :=
  [(stateAddr j+24,stateAddr j+32),(stateAddr i+24,stateAddr i+40),
   (d.entry j,d.entry j+24*n),(d.bucket i,d.bucket i+8*d.modulus i)]

structure WriteBack (d : WalkPlan) (s t : MachineState) (i j n : Nat) : Prop where
  mem : MemEqOutside (putRange d i j n) s t
  regs : RegsPreserved [.x6,.x7,.x8,.x9,.x13,.x14,.x15,.x16,.x17,.x28,.x29] s t
  sel : extractWord32 (t.getMem (BitVec.ofNat 64 (stateAddr j+24))) 1 =
    extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr j+24))) 1
  cnt : countAt t (stateAddr i) = countAt s (stateAddr i)

variable {j n : Nat}

theorem WriteBack.fixed (w : WriteBack d s t i j n) (h : d.Valid)
    (il : 1 ≤ i) (ih : i < d.width) (jl : 2*i ≤ j) (jh : j ≤ 2*i+1) (le : n ≤ d.capacity j) :
    Fixed d s t := by
  have bounds := d.bounds
  have a := (h.1 j (by omega) (by omega)).2.1
  have b := WalkPlan.entry_room h (i := j) (by omega) (by omega)
  obtain ⟨c,e⟩ := WalkPlan.bucket_room h il ih
  refine ⟨?_,?_,?_,?_,fun r hr => w.regs r ((by decide : ∀ r ∈ [Reg.x1,.x2,.x18,.x22,.x23],
    r ∉ [Reg.x6,.x7,.x8,.x9,.x13,.x14,.x15,.x16,.x17,.x28,.x29]) r hr)⟩
  · by_cases eq : i = 1
    · exact eq ▸ w.cnt
    unfold countAt
    apply congrArg (fun x => (extractWord32 x 0).toNat)
    apply w.mem
    simp only [putRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,stateAddr]
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  · intro l hl off ho bound
    apply w.mem
    simp only [putRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,stateAddr]
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  · apply w.mem
    simp only [putRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,stateAddr]
    change (4104 < _ ∨ _ ≤ 4104) ∧ (4104 < _ ∨ _ ≤ 4104) ∧ (4104 < _ ∨ _ ≤ 4104) ∧ (4104 < _ ∨ _ ≤ 4104)
    omega
  · intro p hp
    apply w.mem
    simp only [putRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,stateAddr] at hp ⊢
    omega

theorem WriteBack.other (w : WriteBack d s t i j n) (h : d.Valid)
    (il : 1 ≤ i) (ih : i < d.width) (jl : 2*i ≤ j) (jh : j ≤ 2*i+1) (le : n ≤ d.capacity j)
    (k : Nat) (kl : 1 ≤ k) (kh : k < d.width) (ne : k ≠ i) : Unchanged d s t k := by
  have bounds := d.bounds
  have a := (h.1 j (by omega) (by omega)).2.1
  have b := WalkPlan.entry_room h (i := j) (by omega) (by omega)
  obtain ⟨c,e⟩ := WalkPlan.bucket_room h il ih
  have read (x : Nat) (hx : x < 2^64)
      (g : (x < stateAddr j+24 ∨ stateAddr j+32 ≤ x) ∧
        (x < stateAddr i+24 ∨ stateAddr i+40 ≤ x) ∧
        (x < d.entry j ∨ d.entry j+24*n ≤ x) ∧
        (x < d.bucket i ∨ d.bucket i+8*d.modulus i ≤ x)) :
      t.getMem (BitVec.ofNat 64 x) = s.getMem (BitVec.ofNat 64 x) := by
    apply w.mem
    rw [bv_ofNat_toNat_of_lt hx]
    simpa [putRange] using g
  unfold stateAddr at read
  constructor
  · by_cases eq : k = j
    · exact eq.symm ▸ w.sel
    unfold stateAddr
    rw [read _ (by omega) (by omega)]
  · unfold stateAddr
    exact read _ (by omega) (by omega)
  · obtain ⟨lo,up⟩ := WalkPlan.bucket_room h kl kh
    have sep : d.bucket i+8*d.modulus i ≤ d.bucket k ∨ d.bucket k+8*d.modulus k ≤ d.bucket i := by
      rcases lt_or_gt_of_ne ne with g|g
      · exact Or.inr (WalkPlan.buckets_before h kl g ih)
      · exact Or.inl (WalkPlan.buckets_before h il g kh)
    intro x xl xh
    exact read x (by omega) (by omega)
  · intro l ll lh
    have hl := (h.1 l (by omega) (by omega)).2.1
    have hu := WalkPlan.entry_room h (i := l) (by omega) (by omega)
    have sep : d.entry j+24*d.capacity j ≤ d.entry l ∨ d.entry l+24*d.capacity l ≤ d.entry j := by
      rcases lt_or_gt_of_ne (show l ≠ j by omega) with g|g
      · exact Or.inr (WalkPlan.slab_before h (by omega) g (by omega))
      · exact Or.inl (WalkPlan.slab_before h (by omega) g (by omega))
    constructor
    · by_cases eq : l = i
      · exact eq.symm ▸ w.cnt
      unfold countAt stateAddr
      rw [read _ (by omega) (by omega)]
    · intro x xl xh
      exact read x (by omega) (by omega)

theorem Queues.same {b m side eb : Nat} {es : List PEnt} (a : Queues s b m side eb es n)
    (g : ∀ p, t.getMem p = s.getMem p) : Queues t b m side eb es n := by
  intro x hx
  obtain ⟨hd,tl,ch⟩ := a x hx
  refine ⟨?_,?_,Chain.congr (fun _ _ => by unfold fld lw; rw [g]) ch⟩
  · rw [MachineState.getHalfword,g]; exact hd
  · rw [MachineState.getHalfword,g]; exact tl

theorem put_back (hc : WalkW im pc ra xp) (back : LoopBack im pc) (hp : s.pc = pc+372)
    (sp : 0xf91000 ≤ (s.getReg .x2).toNat) (ra1 : s.getReg .x1 = ra) (h : d.Valid)
    (il : 1 ≤ i) (ih : i < d.width) {st : Nat} {tip : Bool} {es ds : List PEnt} {e : PEnt}
    (room : es.length < d.capacity (2*i+st%2))
    (input : PutInput s i st (d.modulus i) (d.bucket i) (d.entry (2*i+st%2))
      (d.entry (2*i+(1-st%2))) tip es ds e) :
    let j := 2*i+st%2
    let l := 2*i+(1-st%2)
    ∃ t k n, (k = 7 ∨ k = 13) ∧ n ≤ 4 ∧ Steps im s (35+xp+k+n) (47+xp+k+n) t ∧ t.pc = pc ∧ Here t i ∧
      WriteBack d s t i j (es.length+1) ∧ Fixed d s t ∧ Outside d s t i ∧
      (∀ a, 1 ≤ a → a < d.width → a ≠ i → Unchanged d s t a) ∧
      countAt t (stateAddr j) = es.length+1 ∧ Saved t (d.entry j) tip (es++[e]) ∧
      Queues t (d.bucket i) (d.modulus i) (st%2) (d.entry j) (es++[e]) (es.length+1) ∧
      Queues t (d.bucket i) (d.modulus i) (1-st%2) (d.entry l) ds ds.length ∧
      Cursor d t i (st+1) (putPairs (d.modulus i) st (es++[e]) ds) := by
  have bounds := d.bounds
  intro j l
  obtain ⟨u,k,hk,ru,pu,gu,x8,x9,cnt,sel,mu,save,own,opp,count,wait⟩ :=
    hc.put s i st _ _ _ _ tip es ds e hp ra1 input
  rw [BitVec.add_assoc] at pu
  obtain ⟨v,n,hn,rv,pv,gv,mv⟩ := back u pu (by rw [gu _ (by decide)]; exact sp)
  have wr : WriteBack d s v i j (es.length+1) :=
    ⟨fun p hp => (mv p).trans (mu p hp),gu.trans gv (by decide) (by decide),
     by rw [mv]; exact sel,by unfold countAt; rw [mv]; exact count⟩
  have jl : 2*i ≤ j := by unfold j; omega
  have jh : j ≤ 2*i+1 := by unfold j; omega
  have fixed := wr.fixed h il ih jl jh room
  have other := wr.other h il ih jl jh room
  refine ⟨v,k,n,hk,hn,ru.trans rv,pv,⟨(gv _ (by decide)).trans x8,(gv _ (by decide)).trans x9,
    (fixed.regs _ (by decide)).trans input.base⟩,wr,fixed,
    fun a lo hi sub => other a lo hi (fun eq => sub (eq.symm ▸ Sub.reflZ i)),other,
    by unfold countAt; rw [mv]; exact cnt,save.same mv,own.same mv,opp.same mv,?_⟩
  · rw [input.len] at wait
    exact (pending_cursor wait).same mv

theorem ask_fixed (hi : i < 2*d.width) (reg : RegsPreserved askClob s t)
    (mem : MemEqOutside (joinRange i) s t) : Fixed d s t := by
  have bounds := d.bounds
  refine ⟨?_,?_,?_,?_,fun r hr => reg r ((by decide : ∀ r ∈ [Reg.x1,.x2,.x18,.x22,.x23],
    r ∉ askClob) r hr)⟩
  · unfold countAt
    apply congrArg (fun x => (extractWord32 x 0).toNat)
    apply mem
    simp only [joinRange,askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,stateAddr]
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  · intro j hj off ho bound
    apply mem
    simp only [joinRange,askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true,stateAddr]
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  · apply mem
    simp only [joinRange,askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true,stateAddr]
    change (4104 < _ ∨ _ ≤ 4104) ∧ (4104 < _ ∨ _ ≤ 4104) ∧ (4104 < _ ∨ _ ≤ 4104)
    omega
  · intro p hp
    apply mem
    simp only [joinRange,askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true,stateAddr] at hp ⊢
    omega

theorem TreeAt.reframe {ends : List (List Node)} {k x m cap st : Nat} {tl tr : Tr}
    {l r : PSt} {es : List PEnt} {old : List (Nat × Nat)}
    (at' : TreeAt d s (.join m cap tl tr) i (.join es l r st old))
    (h : d.Valid) (rows : Rows d s ends (.join m cap tl tr) i k x)
    (ev : Even (.join m cap tl tr) (.join es l r st old))
    (idx : Indexed (.join es l r st old)) (root : i = 1 → es = [])
    (read : ∀ a, 0x40000 ≤ a → a < 0xdad2a0 →
      a < stateAddr i+32 ∨ stateAddr i+40 ≤ a →
      t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) :
    Outside d s t i ∧ countAt t (stateAddr i) = es.length ∧ Saved t (d.entry i) false es ∧
    Children d t i m l r ∧ TreeAt d t tl (2*i) l ∧ TreeAt d t tr (2*i+1) r := by
  have bounds := d.bounds
  have le := (at'.saved rows ev).2.1
  obtain ⟨il,ih,_,mod,_,_,_,rl,rr⟩ := rows
  obtain ⟨cnt,rec',_,ch,al,ar⟩ := at'
  obtain ⟨_,_,_,el,er⟩ := ev
  obtain ⟨_,_,xl,xr⟩ := idx
  unfold stateAddr at read
  have same (a : Nat) (lo : 0x700000 ≤ a) (up : a < d.limit) :=
    read a (by omega) (by omega) (by omega)
  have bd := (WalkPlan.bucket_room h (i := 1) le_rfl (by omega)).2
  have slab (j : Nat) (jl : 2 ≤ j) (jh : j < 2*d.width) :
      Eqr s t (d.entry j) (d.entry j+24*d.capacity j) := by
    have := (h.1 j jl jh).2.1
    have := WalkPlan.entry_room h jl jh
    intro a l u
    exact same a (by omega) (by omega)
  have count (j : Nat) (jh : j < 2*d.width) : countAt t (stateAddr j) = countAt s (stateAddr j) := by
    unfold countAt stateAddr
    rw [read _ (by omega) (by omega) (by omega)]
  have first : 0x700000 ≤ d.bucket 1 := by
    have := (h.1 2 (by decide) (by omega)).2.1
    have := WalkPlan.entry_room h (i := 2) (by decide) (by omega)
    omega
  have other (j : Nat) (jl : 1 ≤ j) (jh : j < d.width) (ne : j ≠ i) : Unchanged d s t j := by
    constructor
    · unfold stateAddr
      rw [read _ (by omega) (by omega) (by omega)]
    · unfold stateAddr
      exact read _ (by omega) (by omega) (by omega)
    · obtain ⟨lo,up⟩ := WalkPlan.bucket_room h jl jh
      intro a l u
      exact same a (by omega) (by omega)
    · exact fun a l u => ⟨count a (by omega),slab a (by omega) (by omega)⟩
  have below (j : Nat) (g : i < j) : Below d s t j := by
    intro a sub hi
    have := sub.geZ
    exact other a (by omega) hi (by omega)
  refine ⟨fun a lo hi sub => other a lo hi (fun eq => sub (eq.symm ▸ Sub.reflZ i)),
    (count i (by omega)).trans cnt,?_,?_,
    al.frame h rl el xl (below _ (by omega)) (count _ (by omega)) (slab _ (by omega) (by omega)),
    ar.frame h rr er xr (below _ (by omega)) (count _ (by omega)) (slab _ (by omega) (by omega))⟩
  · by_cases eq : i = 1
    · simp [root eq,Saved,Entries,EntsAt]
    exact rec'.frame le (slab i (by omega) (by omega))
  · subst m
    have lc := (al.saved rl el).2.1
    have rc := (ar.saved rr er).2.1
    have hz : MEMORY_BYTES = 2^24 := rfl
    have ba := (h.2 i il ih).1
    obtain ⟨lo,up⟩ := WalkPlan.bucket_room h il ih
    have bl := WalkPlan.entry_room h (i := 2*i) (by omega) (by omega)
    have br := WalkPlan.entry_room h (i := 2*i+1) (by omega) (by omega)
    refine ⟨ch.1.stage ba (by omega) (by decide) (by omega) ?_,
            ch.2.stage ba (by omega) (by decide) (by omega) ?_⟩
    · rintro a (⟨a1,a2⟩|⟨a1,a2⟩)
      · exact slab (2*i) (by omega) (by omega) a a1 (by omega)
      · exact same a (by omega) (by omega)
    · rintro a (⟨a1,a2⟩|⟨a1,a2⟩)
      · exact slab (2*i+1) (by omega) (by omega) a a1 (by omega)
      · exact same a (by omega) (by omega)

theorem TreeAt.replaceQueue {ends : List (List Node)} {k x m cap st : Nat} {tl tr : Tr}
    {l r : PSt} {es : List PEnt} {old q : List (Nat × Nat)}
    (at' : TreeAt d s (.join m cap tl tr) i (.join es l r st old))
    (h : d.Valid) (rows : Rows d s ends (.join m cap tl tr) i k x)
    (ev : Even (.join m cap tl tr) (.join es l r st old))
    (idx : Indexed (.join es l r st old)) (root : i = 1 → es = [])
    (read : ∀ a, 0x40000 ≤ a → a < 0xdad2a0 →
      a < stateAddr i+32 ∨ stateAddr i+40 ≤ a →
      t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) (cur : Cursor d t i st q) :
    Outside d s t i ∧ TreeAt d t (.join m cap tl tr) i (.join es l r st q) := by
  obtain ⟨out,cnt,save,ch,al,ar⟩ := at'.reframe h rows ev idx root read
  exact ⟨out,cnt,save,cur,ch,al,ar⟩

theorem TreeAt.take {ends : List (List Node)} {k x m cap st : Nat} {tl tr : Tr}
    {l r : PSt} {es : List PEnt} {p : Nat × Nat} {q : List (Nat × Nat)}
    (at' : TreeAt d s (.join m cap tl tr) i (.join es l r st (p::q)))
    (h : d.Valid) (rows : Rows d s ends (.join m cap tl tr) i k x)
    (ev : Even (.join m cap tl tr) (.join es l r st (p::q)))
    (idx : Indexed (.join es l r st (p::q))) (root : i = 1 → es = [])
    (mem : MemEqOutside (joinRange i) s t) (cur : Cursor d t i st q) :
    Outside d s t i ∧ TreeAt d t (.join m cap tl tr) i (.join es l r st q) := by
  apply at'.replaceQueue h rows ev idx root _ cur
  intro a lo up g
  apply mem
  rw [bv_ofNat_toNat_of_lt (by omega)]
  simp only [joinRange,askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,and_true]
  omega

structure Filling (d : WalkPlan) (m n : Nat) (l r : Tr) (i : Nat) (es : List PEnt)
    (s : MachineState) (a : HalfP) : Prop where
  tree : TreeAt d s (.join m n l r) i (.join es a.l a.r a.s a.q)
  even : Even (.join m n l r) (.join es a.l a.r a.s a.q)
  refs : Indexed (.join es a.l a.r a.s a.q)

def FillPost (pc : Word) (d : WalkPlan) (m n : Nat) (l r : Tr) (i : Nat) (es : List PEnt)
    (s : MachineState) (a : HalfP) (u : MachineState) (y : Bool × HalfP) (cost calls : Nat) :=
  Fixed d s u ∧ Outside d s u i ∧ Filling d m n l r i es u y.2 ∧
  calls + Z.have' a.l + Z.have' a.r = Z.have' y.2.l + Z.have' y.2.r ∧
  if y.1 then cost ≤ 192*calls+2 ∧ u.pc = pc+160 ∧ y.2.q ≠ [] ∧ Here u i ∧
    (u.getReg .x6).toNat = headAt u i
  else cost ≤ 192*calls+12+max (Z.fz l) (Z.fz r) ∧ u.pc = pc+572 ∧ y.2.q = []

def FillOK (im : Image) (pc : Word) (d : WalkPlan) (ends : List (List Node))
    (m n : Nat) (l r : Tr) (i k x : Nat) : Prop :=
  ∀ (s : MachineState) (es : List PEnt) (a : HalfP) (fuel : Nat),
    l.cap+r.cap ≤ fuel+a.s → (i = 1 → es = []) →
    WalkPlan.Descriptors d s ends → Rows d s ends (.join m n l r) i k x →
    s.pc = pc → Here s i → s.getReg .x22 = 0x1000 → s.getReg .x23 = 135 →
    0xf91000 ≤ (s.getReg .x2).toNat → s.getMem 0x1008 = BitVec.ofNat 64 d.tree → Filling d m n l r i es s a →
    Amt im s (fillP m (nextP (htCtx d.layer d.tree ends) l (k-1) (2*x))
      (nextP (htCtx d.layer d.tree ends) r (k-1) (2*x+1)) fuel a)
      (192*(Z.most l+Z.most r-(Z.have' a.l+Z.have' a.r))+12+max (Z.fz l) (Z.fz r))
      (FillPost pc d m n l r i es s a)

/-- Yukon K18 L1: `FillOK` with x1 = `ra` beside sp. -/
def FillOKW (im : Image) (pc ra : Word) (d : WalkPlan) (ends : List (List Node))
    (m n : Nat) (l r : Tr) (i k x : Nat) : Prop :=
  ∀ (s : MachineState) (es : List PEnt) (a : HalfP) (fuel : Nat),
    l.cap+r.cap ≤ fuel+a.s → (i = 1 → es = []) →
    WalkPlan.Descriptors d s ends → Rows d s ends (.join m n l r) i k x →
    s.pc = pc → Here s i → s.getReg .x22 = 0x1000 → s.getReg .x23 = 135 →
    0xf91000 ≤ (s.getReg .x2).toNat → s.getReg .x1 = ra → s.getMem 0x1008 = BitVec.ofNat 64 d.tree →
    Filling d m n l r i es s a →
    Amt im s (fillP m (nextP (htCtx d.layer d.tree ends) l (k-1) (2*x))
      (nextP (htCtx d.layer d.tree ends) r (k-1) (2*x+1)) fuel a)
      (192*(Z.most l+Z.most r-(Z.have' a.l+Z.have' a.r))+12+max (Z.fz l) (Z.fz r))
      (FillPost pc d m n l r i es s a)

theorem Unchanged.same (mem : ∀ a, t.getMem a = s.getMem a) : Unchanged d s t i :=
  ⟨by rw [mem],mem _,fun _ _ _ => mem _,fun _ _ _ =>
    ⟨by unfold countAt; rw [mem],fun _ _ _ => mem _⟩⟩

theorem Fixed.dispatch (mem : ∀ a, t.getMem a = s.getMem a)
    (reg : RegsPreserved [.x6,.x7,.x8,.x9] s t) : Fixed d s t :=
  ⟨by unfold countAt; rw [mem],fun _ _ _ _ _ => mem _,mem _,fun _ _ => mem _,fun r hr =>
    reg r ((by decide : ∀ r ∈ [Reg.x1,.x2,.x18,.x22,.x23],r ∉ [Reg.x6,.x7,.x8,.x9]) r hr)⟩

theorem Rows.cap {ends : List (List Node)} {k x : Nat} {l : Tr}
    (rows : Rows d s ends l i k x) : d.capacity i = l.cap := by
  cases l <;> exact rows.2.2.1

theorem Filling.same {ends : List (List Node)} {k x m n : Nat} {l r : Tr}
    {a : HalfP} {es : List PEnt}
    (f : Filling d m n l r i es s a) (h : d.Valid)
    (rows : Rows d s ends (.join m n l r) i k x) (mem : ∀ p, t.getMem p = s.getMem p) :
    Filling d m n l r i es t a :=
  ⟨f.tree.frame h rows f.even f.refs (fun _ _ _ => Unchanged.same mem)
    (by unfold countAt; rw [mem]) (fun _ _ _ => mem _),f.even,f.refs⟩

theorem fill_stop (hc : WalkW im pc ra xp)
    {ends : List (List Node)} {m n k x fuel : Nat} {l r : Tr} {es : List PEnt} {a : HalfP}
    (h : d.Valid) (hd : WalkPlan.Descriptors d s ends) (rows : Rows d s ends (.join m n l r) i k x)
    (hp : s.pc = pc) (node : Here s i) (f : Filling d m n l r i es s a)
    (enough : l.cap+r.cap ≤ fuel+a.s)
    (stop : a.q ≠ [] ∨ fuel = 0 ∨
      d.capacity (2*i+a.s%2) ≤ countAt s (stateAddr (2*i+a.s%2))) :
    Amt im s (fillP m (nextP (htCtx d.layer d.tree ends) l (k-1) (2*x))
      (nextP (htCtx d.layer d.tree ends) r (k-1) (2*x+1)) fuel a)
      (192*(Z.most l+Z.most r-(Z.have' a.l+Z.have' a.r))+12+max (Z.fz l) (Z.fz r))
      (FillPost pc d m n l r i es s a) := by
  obtain ⟨u,run,reg,mem,exit⟩ := dispatch_run hc s hp hd rows.1 rows.2.1 node f.tree.2.2.1
  have fixed := Fixed.dispatch (d := d) mem reg
  have far : Outside d s u i := fun _ _ _ _ => Unchanged.same mem
  have fu := f.same h rows mem
  by_cases wait : a.q ≠ []
  · simp only [if_pos wait] at run exit
    have answer : fillP m (nextP (htCtx d.layer d.tree ends) l (k-1) (2*x))
        (nextP (htCtx d.layer d.tree ends) r (k-1) (2*x+1)) fuel a = pure (true,a) := by
      have empty : a.q.isEmpty = false := List.isEmpty_eq_false_iff.mpr wait
      cases fuel <;> simp [fillP,empty]
    rw [answer]
    refine (Amt.steps (k1 := 2) (K := 0) run le_rfl le_rfl (Amt.pure ?_)).mono
      (by omega) (fun _ _ _ _ _ g => g)
    exact ⟨fixed,far,fu,by simp,by simp only [if_true]; exact
      ⟨le_rfl,exit.1,wait,exit.2.1,by unfold headAt; rw [mem]; exact exit.2.2⟩⟩
  have empty : a.q = [] := not_not.mp wait
  obtain ⟨_,_,_,_,_,_,_,rl,rr⟩ := rows
  obtain ⟨_,ll,lr,el,er⟩ := f.even
  obtain ⟨_,_,_,_,al,ar⟩ := f.tree
  have left := (al.saved rl el).1
  have right := (ar.saved rr er).1
  have full : d.capacity (2*i+a.s%2) ≤ countAt s (stateAddr (2*i+a.s%2)) := by
    rcases stop with w|e|g
    · contradiction
    · have := Z.Even.capZ el
      have := Z.Even.capZ er
      rcases Nat.mod_two_eq_zero_or_one a.s with eq|eq
      · rw [eq,Nat.add_zero,rl.cap,left]; omega
      · rw [eq,rr.cap,right]; omega
    · exact g
  simp only [if_neg wait,if_neg (Nat.not_lt.mpr full)] at run exit
  have answer : fillP m (nextP (htCtx d.layer d.tree ends) l (k-1) (2*x))
      (nextP (htCtx d.layer d.tree ends) r (k-1) (2*x+1)) fuel a = pure (false,a) := by
    cases fuel with
    | zero => simp [fillP,empty]
    | succ fuel =>
      by_cases side : a.s%2 = 0
      · rw [side,Nat.add_zero,rl.cap,left] at full
        simp [fillP,empty,side,Z.next_full el full]
        rw [← empty]
      · rw [show a.s%2 = 1 by omega,rr.cap,right] at full
        simp [fillP,empty,side,Z.next_full er full]
        rw [← empty]
  rw [answer]
  refine (Amt.steps (k1 := 10) (K := 0) run le_rfl le_rfl (Amt.pure ?_)).mono
    (by omega) (fun _ _ _ _ _ g => g)
  exact ⟨fixed,far,fu,by simp,by simp only [Bool.false_eq_true,if_false]; exact
    ⟨by omega,exit.2,empty⟩⟩

def isLeaf : Tr → Bool
  | .tip _ => true
  | .join .. => false

def NextPost (pc : Word) (d : WalkPlan) (l : Tr) (i : Nat) (a : PSt)
    (s t : MachineState) (y : Bool × PSt) (cost calls : Nat) : Prop :=
  Fixed d s t ∧ Outside d s t i ∧ Even l y.2 ∧ Indexed y.2 ∧
  calls + Z.have' a = Z.have' y.2 ∧
  if y.1 then cost + 84 ≤ 192*calls ∧ t.pc = pc+372 ∧ Here t i ∧
    ∃ b e, y.2 = Z.push e b ∧ b.es = a.es ∧ Ready t (isLeaf l) b.es.length e ∧
      TreeAt d t l i b ∧ Even l b ∧ Indexed b
  else cost ≤ 192*calls+Z.fz l ∧ t.pc = pc+572 ∧ y.2.es = a.es ∧
    TreeAt d t l i y.2

def NextOK (im : Image) (pc : Word) (d : WalkPlan) (ends : List (List Node))
    (l : Tr) (i k x : Nat) : Prop :=
  ∀ (s : MachineState) (a : PSt), WalkPlan.Descriptors d s ends → Rows d s ends l i k x →
    s.pc = (if s.getMem (BitVec.ofNat 64 (stateAddr i+40)) = 0 then pc else pc+48) →
    Here s i → s.getReg .x6 = BitVec.ofNat 64 a.es.length →
    s.getReg .x7 = s.getMem (BitVec.ofNat 64 (stateAddr i+40)) →
    s.getReg .x22 = 0x1000 → s.getReg .x23 = 135 → 0xf91000 ≤ (s.getReg .x2).toNat →
    s.getMem 0x1008 = BitVec.ofNat 64 d.tree → TreeAt d s l i a → Even l a → Indexed a → a.es.length < l.cap →
    Amt im s (nextP (htCtx d.layer d.tree ends) l k x a) (192*(Z.most l-Z.have' a)+Z.fz l)
      (NextPost pc d l i a s)

/-- Yukon K18 L1: `NextOK` with x1 = `ra` beside sp. -/
def NextOKW (im : Image) (pc ra : Word) (d : WalkPlan) (ends : List (List Node))
    (l : Tr) (i k x : Nat) : Prop :=
  ∀ (s : MachineState) (a : PSt), WalkPlan.Descriptors d s ends → Rows d s ends l i k x →
    s.pc = (if s.getMem (BitVec.ofNat 64 (stateAddr i+40)) = 0 then pc else pc+48) →
    Here s i → s.getReg .x6 = BitVec.ofNat 64 a.es.length →
    s.getReg .x7 = s.getMem (BitVec.ofNat 64 (stateAddr i+40)) →
    s.getReg .x22 = 0x1000 → s.getReg .x23 = 135 → 0xf91000 ≤ (s.getReg .x2).toNat →
    s.getReg .x1 = ra →
    s.getMem 0x1008 = BitVec.ofNat 64 d.tree → TreeAt d s l i a → Even l a → Indexed a → a.es.length < l.cap →
    Amt im s (nextP (htCtx d.layer d.tree ends) l k x a) (192*(Z.most l-Z.have' a)+Z.fz l)
      (NextPost pc d l i a s)

theorem NextOK.w {ends : List (List Node)} {l : Tr} {k x : Nat} (h : NextOK im pc d ends l i k x) :
    NextOKW im pc ra d ends l i k x :=
  fun s a hd rows hp node num ptr base m135 sp _ tree at' ev idx lt =>
    h s a hd rows hp node num ptr base m135 sp tree at' ev idx lt

theorem next_tip (hc : WalkW im pc ra xp) {ends : List (List Node)} {k x n : Nat}
    (loc : Located d.layer (.tip n) i k x) (h : d.Valid) :
    NextOKW im pc ra d ends (.tip n) i k x := by
  have bounds := d.bounds
  intro s a hd rows hp node num ptr base m _ _ tree at' ev idx lt
  cases a with
  | join => exact at'.elim
  | tip es =>
    obtain ⟨rfl',branch⟩ := loc.tip
    subst n
    change es.length < mNonce d.layer at lt
    have hnonce : mNonce d.layer ≤ 8 := by
      exact (by decide : ∀ l < 4, mNonce l ≤ 8) _ d.layer.isLt
    have rr := rows
    obtain ⟨lo,hi,_,lf,_,pn,_⟩ := rr
    have nz : s.getMem (BitVec.ofNat 64 (stateAddr i+40)) ≠ 0 := by
      rw [pn]
      intro e
      have c := congrArg BitVec.toNat e
      rw [bv_ofNat_toNat_of_lt (by omega)] at c
      change _ = 0 at c
      omega
    rw [if_neg nz] at hp
    rw [nextP,if_pos lt]
    have z := tip_run hc s hp (n := es.length) rows branch (by omega) node base m tree num ptr
    simp only [Z.most,Z.have',Z.fz]
    refine Amt.bind z (by omega) ?_
    rintro t e cost calls le ⟨rfl,pt,ready,reg,mem⟩
    have fixed := ask_fixed (d := d) hi reg (i := i) (fun j hj => mem j (fun x hx => hj x (List.mem_cons_of_mem _ hx)))
    have eq (a : Nat) (l : 0x40000 ≤ a) (u : a < 2^64) :
        t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
      apply mem
      rw [bv_ofNat_toNat_of_lt u]
      simp only [askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      omega
    have b := (WalkPlan.bucket_room h (i := 1) le_rfl (by omega)).2
    have slab (j : Nat) (jl : 2 ≤ j) (jh : j < 2*d.width) :
        Eqr s t (d.entry j) (d.entry j+24*d.capacity j) := by
      have := (h.1 j jl jh).2.1
      have := WalkPlan.entry_room h jl jh
      intro a l u
      exact eq a (by omega) (by omega)
    have cnt (j : Nat) (jh : j < 2*d.width) : countAt t (stateAddr j) = countAt s (stateAddr j) := by
      unfold countAt stateAddr
      rw [eq _ (by omega) (by omega)]
    have far : Outside d s t i := by
      intro j jl jh _
      have := (h.1 2 (by decide) (by omega)).2.1
      have := WalkPlan.entry_room h (i := 2) (by decide) (by omega)
      obtain ⟨lb,ub⟩ := WalkPlan.bucket_room h jl jh
      refine ⟨?_,?_,fun a l u => eq a (by omega) (by omega),fun a l u =>
        ⟨cnt a (by omega),slab a (by omega) (by omega)⟩⟩
      · unfold stateAddr; rw [eq _ (by omega) (by omega)]
      · unfold stateAddr; exact eq _ (by omega) (by omega)
    have saved := at'.2.frame (show es.length ≤ d.capacity i by rw [rows.cap]; exact ev)
      (slab i (by omega) hi)
    refine Amt.pure ⟨fixed,far,by simp [Even]; omega,True.intro,by simp [Z.have',Nat.add_comm],?_⟩
    exact ⟨by omega,pt,node.keep reg (by decide),.tip es,e,rfl,rfl,ready,
      ⟨(cnt i hi).trans at'.1,saved⟩,ev,idx⟩

theorem next_join (hc : WalkW im pc ra xp) {ends : List (List Node)}
    {m n k x : Nat} {l r : Tr} (il : 2 ≤ i)
    (loc : Located d.layer (.join m n l r) i k x) (h : d.Valid)
    (fill : FillOKW im pc ra d ends m n l r i k x) :
    NextOKW im pc ra d ends (.join m n l r) i k x := by
  have bounds := d.bounds
  intro s a hd rows hp node num ptr base m135 sp ra1 tree at' ev idx lt
  cases a with
  | tip => exact at'.elim
  | join es u v st q =>
    change es.length < n at lt
    have hut := Z.Even.mostZ ev.2.2.2.1
    have hvt := Z.Even.mostZ ev.2.2.2.2
    rw [rows.2.2.2.2.2.1,if_pos rfl] at hp
    have run := fill s es ⟨u,v,st,q⟩ (l.cap+r.cap) (by omega) (by omega)
      hd rows hp node base m135 sp ra1 tree ⟨at',ev,idx⟩
    rw [nextP,if_pos lt]
    simp only [Z.most,Z.have',Z.fz] at run ⊢
    refine Amt.bind run (by omega) ?_
    rintro t ⟨ok,⟨a,b,j,qs⟩⟩ cost calls le ⟨f,far,⟨atT,evT,idxT⟩,num,exit⟩
    dsimp only at atT evT idxT num exit
    cases ok with
    | false =>
      simp only [Bool.false_eq_true,if_false] at exit
      exact Amt.pure ⟨f,far,evT,idxT,by simp only [Z.have']; omega,by
        simp only [Bool.false_eq_true,if_false,Z.fz]
        exact ⟨by have := exit.1; omega,exit.2.1,rfl,atT⟩⟩
    | true =>
      simp only [if_true] at exit
      obtain ⟨bill,pt,ne,here,head⟩ := exit
      cases qs with
      | nil => exact absurd rfl ne
      | cons p rest =>
        have rt := f.rows rows
        have z := join_run hc t pt h (f.descriptors hd) rt atT evT (idxT.1 p List.mem_cons_self)
          loc.1 (by have := loc.2.1; have := rows.2.1; omega) (by omega) loc.join.2.1 here
          ((f.regs _ (by decide)).trans base) ((f.regs _ (by decide)).trans m135)
          (f.tree.trans tree) head
        have ha := Z.Even.mostZ evT.2.2.2.1
        have hb := Z.Even.mostZ evT.2.2.2.2
        refine Amt.bind z (by omega) ?_
        rintro w e fee blocks low ⟨rfl,pw,ready,li,ri,reg,mem,cur⟩
        obtain ⟨far',atW⟩ := atT.take h rt evT idxT (by omega) mem cur
        have ff := f.trans (ask_fixed (d := d) (i := i) (by have := rows.2.1; omega) reg mem)
        refine Amt.pure ⟨ff,far.trans far',⟨by simp; omega,evT.2⟩,idxT.pop e li ri,
          by simp only [Z.have',List.length_append,List.length_cons,List.length_nil]; omega,?_⟩
        exact ⟨by omega,pw,here.keep reg (by decide),.join es a b j rest,e,rfl,rfl,ready,
          atW,⟨evT.1,evT.2⟩,⟨fun g hg => idxT.1 g (List.mem_cons_of_mem _ hg),idxT.2⟩⟩

theorem TreeAt.records {l : Tr} {a : PSt} (g : TreeAt d s l i a) :
    Saved s (d.entry i) (isLeaf l) a.es := by
  cases l <;> cases a
  · exact g.2
  · exact g.elim
  · exact g.elim
  · exact g.2.1

theorem TreeAt.push {ends : List (List Node)} {k x : Nat} {l : Tr} {a : PSt} {e : PEnt}
    (g : TreeAt d s l i a) (h : d.Valid) (rows : Rows d s ends l i k x)
    (ev : Even l a) (idx : Indexed a) (below : Below d s t i)
    (cnt : countAt t (stateAddr i) = a.es.length+1)
    (saved : Saved t (d.entry i) (isLeaf l) (a.es++[e])) : TreeAt d t l i (Z.push e a) := by
  cases l with
  | tip =>
    cases a with
    | tip es => exact ⟨by simpa [PSt.es] using cnt,saved⟩
    | join => exact g.elim
  | join m n l r =>
    cases a with
    | tip => exact g.elim
    | join es u v j q =>
      obtain ⟨il,ih,_,mod,_,_,_,rl,rr⟩ := rows
      obtain ⟨_,_,cur,ch,al,ar⟩ := g
      obtain ⟨_,_,_,el,er⟩ := ev
      obtain ⟨ok,_,xl,xr⟩ := idx
      have lc := (al.saved rl el).2.1
      have rc := (ar.saved rr er).2.1
      have gi := below i (Sub.reflZ i) ih
      have gl := gi.child (2*i) le_rfl (by omega)
      have gr := gi.child (2*i+1) (by omega) le_rfl
      refine ⟨?_,saved,gi.cursor lc rc ok cur,gi.children h il ih mod lc rc ch,
        al.frame h rl el xl (fun j sub => below j (Sub.upZ (e := 0) (by decide) sub)) gl.1 gl.2,
        ar.frame h rr er xr (fun j sub => below j (Sub.upZ (e := 1) (by decide) sub)) gr.1 gr.2⟩
      simpa [PSt.es] using cnt

theorem WriteBack.sibling {a b len : Nat} (w : WriteBack d s t i a len)
    (h : d.Valid) (il : 1 ≤ i) (ih : i < d.width) (al : 2*i ≤ a) (ah : a ≤ 2*i+1)
    (bl : 2*i ≤ b) (bh : b ≤ 2*i+1) (ne : b ≠ a) (room : len ≤ d.capacity a) :
    countAt t (stateAddr b) = countAt s (stateAddr b) ∧
    Eqr s t (d.entry b) (d.entry b+24*d.capacity b) := by
  have bounds := d.bounds
  have := (h.1 a (by omega) (by omega)).2.1
  have := (h.1 b (by omega) (by omega)).2.1
  have := WalkPlan.entry_room h (i := a) (by omega) (by omega)
  have := WalkPlan.entry_room h (i := b) (by omega) (by omega)
  obtain ⟨lo,hi⟩ := WalkPlan.bucket_room h il ih
  have sep : d.entry a+24*d.capacity a ≤ d.entry b ∨ d.entry b+24*d.capacity b ≤ d.entry a := by
    rcases lt_or_gt_of_ne ne with g|g
    · exact Or.inr (WalkPlan.slab_before h (by omega) g (by omega))
    · exact Or.inl (WalkPlan.slab_before h (by omega) g (by omega))
  constructor
  · unfold countAt
    apply congrArg (fun x => (extractWord32 x 0).toNat)
    apply w.mem
    simp only [putRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,stateAddr]
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  · intro j jl jh
    apply w.mem
    simp only [putRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,stateAddr]
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega

theorem keep_saved {es : List PEnt} (il : 1 ≤ i) (ih : i < d.width) (root : i = 1 → es = [])
    (cnt : countAt s (stateAddr i) = es.length) (saved : Saved s (d.entry i) false es)
    (le : es.length ≤ d.capacity i) (far : Outside d s t i)
    (eq : i = 1 → countAt t (stateAddr i) = countAt s (stateAddr i)) :
    countAt t (stateAddr i) = es.length ∧ Saved t (d.entry i) false es := by
  by_cases e : i = 1
  · exact ⟨(eq e).trans cnt,by simp [root e,Saved,Entries,EntsAt]⟩
  have g := far (i/2) (by omega) (by omega) (fun sub => by have := sub.geZ; omega)
  have r := g.child i (by omega) (by omega)
  exact ⟨r.1.trans cnt,saved.frame le r.2⟩

theorem Filling.change {ends : List (List Node)} {k x m n : Nat} {l r : Tr}
    {a : HalfP} {es : List PEnt} {b c : PSt} (f : Filling d m n l r i es s a)
    (h : d.Valid) (rows : Rows d s ends (.join m n l r) i k x)
    (root : i = 1 → es = []) (empty : a.q = [])
    (fixed : Fixed d s t) (far : Outside d s t i) (g : Unchanged d s t i)
    (bl : b.es.length = a.l.es.length) (cr : c.es.length = a.r.es.length)
    (eb : Even l b) (ec : Even r c) (ib : Indexed b) (ic : Indexed c)
    (tb : TreeAt d t l (2*i) b) (tc : TreeAt d t r (2*i+1) c)
    (lb : b.es = a.l.es) (rc : c.es = a.r.es) :
    Filling d m n l r i es t ⟨b,c,a.s,[]⟩ := by
  have le := (f.tree.saved rows f.even).2.1
  obtain ⟨il,ih,_,mod,_,_,_,rl,rr⟩ := rows
  obtain ⟨⟨cnt,sv,cur,ch,al,ar⟩,⟨en,ll,lr,el,er⟩,⟨valid,old,_,_⟩⟩ := f
  obtain ⟨cnt',sv'⟩ := keep_saved il ih root cnt sv le far (fun e => e.symm ▸ fixed.root)
  have lc := (al.saved rl el).2.1
  have dr := (ar.saved rr er).2.1
  refine ⟨⟨cnt',sv',empty ▸ g.cursor lc dr valid cur,?_,tb,tc⟩,
    ⟨en,bl.trans ll,cr.trans lr,eb,ec⟩,⟨by simp,?_,ib,ic⟩⟩
  · have z := g.children h il ih mod lc dr ch
    simpa only [Children,lb,rc] using z
  · simpa only [bl,cr] using old

def advance (m : Nat) (a b : PSt) (st : Nat) : HalfP :=
  ⟨a,b,st+1,newP m a.es b.es st⟩

theorem Filling.left (hc : WalkW im pc ra xp) (back : LoopBack im pc)
    {ends : List (List Node)} {k x m n st : Nat} {l r : Tr}
    {a b : PSt} {es : List PEnt} {e : PEnt}
    (f : Filling d m n l r i es s ⟨a,b,st,[]⟩)
    (h : d.Valid) (hd : WalkPlan.Descriptors d s ends) (rows : Rows d s ends (.join m n l r) i k x)
    (root : i = 1 → es = []) (side : st%2 = 0)
    (hp : s.pc = pc+372) (sp : 0xf91000 ≤ (s.getReg .x2).toNat) (ra1 : s.getReg .x1 = ra) (here : Here s (2*i)) (ready : Ready s (isLeaf l) a.es.length e)
    (ev : Even l (Z.push e a)) (idx : Indexed (Z.push e a)) :
    ∃ t c, c ≤ 72 ∧ Steps im s (c-12) c t ∧ t.pc = pc ∧ Here t i ∧
      Fixed d s t ∧ Outside d s t i ∧ Filling d m n l r i es t (advance m (Z.push e a) b st) := by
  have le := (f.tree.saved rows f.even).2.1
  obtain ⟨il,ih,_,mod,row,_,_,rl,rr⟩ := rows
  subst m
  obtain ⟨⟨cnt,sv,_,⟨ql,qr⟩,al,ar⟩,⟨en,ll,lr,el,er⟩,⟨_,old,xl,xr⟩⟩ := f
  dsimp only at ll lr el er old xl xr al ar ql qr
  have room := Z.Even.capZ ev
  rw [Z.push_es,List.length_append,← rl.cap] at room
  have room' : a.es.length < d.capacity (2*i+st%2) := by simp [side]; simpa using room
  have limit := (ar.saved rr er).2.1
  have inp := WalkPlan.put_input h il ih hd row (st := st) (es := a.es) (ds := b.es)
    (e := e) (tip := isLeaf l) (by omega) (by omega) here.base
    ready.valid ready.top ready.low ready.high ready.left ready.right ready.tags room'
  simp only [side,Nat.add_zero,show 1-0 = 1 from rfl] at inp
  have input := inp limit here.id here.row (al.saved rl el).1 al.records ql qr
  have steps := put_back (st := st) (es := a.es) (ds := b.es) (e := e) (tip := isLeaf l)
    hc back hp sp ra1 h il ih room'
  simp only [side,Nat.add_zero,show 1-0 = 1 from rfl,putPairs,if_true] at steps
  obtain ⟨t,c,n,fee,hn,run,pt,hp',w,fix,far,other,count,saved,own,opp,wait⟩ := steps input
  have below (j : Nat) (g : i < j) : Below d s t j :=
    fun z sub hi => other z (by have := sub.geZ; omega) hi (by have := sub.geZ; omega)
  have push := al.push h rl el xl (below _ (by omega)) count saved
  have sib := w.sibling (b := 2*i+1) h il ih (by omega) (by omega) (by omega) (by omega)
    (by omega) room
  have opp' := ar.frame h rr er xr (below _ (by omega)) sib.1 sib.2
  obtain ⟨cnt',sv'⟩ := keep_saved il ih root cnt sv le far (fun _ => w.cnt)
  refine ⟨t,47+xp+c+n,by have := hc.small; omega,by rw [show 47+xp+c+n-12 = 35+xp+c+n by omega]; exact run,pt,hp',fix,far,
    ⟨cnt',sv',?_,⟨?_,opp⟩,push,opp'⟩,⟨en,?_,?_,ev,er⟩,Indexed.newPairs ?_ idx xr⟩
  · simpa only [advance,Z.push_es] using wait
  · simpa only [advance,Z.push_es,List.length_append,List.length_cons,List.length_nil] using own
  · simp only [advance,Z.push_es,List.length_append,List.length_cons,List.length_nil]; omega
  · simp only [advance]; omega
  · intro j hj
    have := old j hj
    simp only [advance,Z.push_es,List.length_append,List.length_cons,List.length_nil]; omega

theorem Filling.right (hc : WalkW im pc ra xp) (back : LoopBack im pc)
    {ends : List (List Node)} {k x m n st : Nat} {l r : Tr}
    {a b : PSt} {es : List PEnt} {e : PEnt}
    (f : Filling d m n l r i es s ⟨a,b,st,[]⟩)
    (h : d.Valid) (hd : WalkPlan.Descriptors d s ends) (rows : Rows d s ends (.join m n l r) i k x)
    (root : i = 1 → es = []) (side : st%2 = 1)
    (hp : s.pc = pc+372) (sp : 0xf91000 ≤ (s.getReg .x2).toNat) (ra1 : s.getReg .x1 = ra) (here : Here s (2*i+1)) (ready : Ready s (isLeaf r) b.es.length e)
    (ev : Even r (Z.push e b)) (idx : Indexed (Z.push e b)) :
    ∃ t c, c ≤ 72 ∧ Steps im s (c-12) c t ∧ t.pc = pc ∧ Here t i ∧
      Fixed d s t ∧ Outside d s t i ∧ Filling d m n l r i es t (advance m a (Z.push e b) st) := by
  have le := (f.tree.saved rows f.even).2.1
  obtain ⟨il,ih,_,mod,row,_,_,rl,rr⟩ := rows
  subst m
  obtain ⟨⟨cnt,sv,_,⟨ql,qr⟩,al,ar⟩,⟨en,ll,lr,el,er⟩,⟨_,old,xl,xr⟩⟩ := f
  dsimp only at ll lr el er old xl xr al ar ql qr
  have room := Z.Even.capZ ev
  rw [Z.push_es,List.length_append,← rr.cap] at room
  have room' : b.es.length < d.capacity (2*i+st%2) := by simp [side]; simpa using room
  have limit := (al.saved rl el).2.1
  have inp := WalkPlan.put_input h il ih hd row (st := st) (es := b.es) (ds := a.es)
    (e := e) (tip := isLeaf r) (by omega) (by omega) here.base
    ready.valid ready.top ready.low ready.high ready.left ready.right ready.tags room'
  simp only [side,Nat.add_zero,show 1-1 = 0 from rfl] at inp
  have input := inp limit here.id here.row (ar.saved rr er).1 ar.records qr ql
  have steps := put_back (st := st) (es := b.es) (ds := a.es) (e := e) (tip := isLeaf r)
    hc back hp sp ra1 h il ih room'
  simp only [side,Nat.add_zero,show 1-1 = 0 from rfl,putPairs,one_ne_zero,if_false] at steps
  obtain ⟨t,c,n,fee,hn,run,pt,hp',w,fix,far,other,count,saved,own,opp,wait⟩ := steps input
  have below (j : Nat) (g : i < j) : Below d s t j :=
    fun z sub hi => other z (by have := sub.geZ; omega) hi (by have := sub.geZ; omega)
  have push := ar.push h rr er xr (below _ (by omega)) count saved
  have sib := w.sibling (b := 2*i) h il ih (by omega) (by omega) (by omega) (by omega)
    (by omega) room
  have opp' := al.frame h rl el xl (below _ (by omega)) sib.1 sib.2
  obtain ⟨cnt',sv'⟩ := keep_saved il ih root cnt sv le far (fun _ => w.cnt)
  refine ⟨t,47+xp+c+n,by have := hc.small; omega,by rw [show 47+xp+c+n-12 = 35+xp+c+n by omega]; exact run,pt,hp',fix,far,
    ⟨cnt',sv',?_,⟨opp,?_⟩,opp',push⟩,⟨en,?_,?_,el,ev⟩,Indexed.newPairs ?_ xl idx⟩
  · simpa only [advance,Z.push_es] using wait
  · simpa only [advance,Z.push_es,List.length_append,List.length_cons,List.length_nil] using own
  · simp only [advance]; omega
  · simp only [advance,Z.push_es,List.length_append,List.length_cons,List.length_nil]; omega
  · intro j hj
    have := old j hj
    simp only [advance,Z.push_es,List.length_append,List.length_cons,List.length_nil]; omega

def FillRun (im : Image) (pc : Word) (d : WalkPlan) (ends : List (List Node))
    (m n : Nat) (l r : Tr) (i k x : Nat) (es : List PEnt)
    (fuel : Nat) (s : MachineState) (a : HalfP) :=
  Amt im s (fillP m (nextP (htCtx d.layer d.tree ends) l (k-1) (2*x))
    (nextP (htCtx d.layer d.tree ends) r (k-1) (2*x+1)) fuel a)
    (192*(Z.most l+Z.most r-(Z.have' a.l+Z.have' a.r))+12+max (Z.fz l) (Z.fz r))
    (FillPost pc d m n l r i es s a)

theorem fill_resume {ends : List (List Node)} {m n k x fuel fee calls z : Nat}
    {l r : Tr} {es : List PEnt} {a b : HalfP}
    (bill : fee+84 ≤ 192*calls) (count : calls+Z.have' a.l+Z.have' a.r = Z.have' b.l+Z.have' b.r)
    (fixed : Fixed d s u) (far : Outside d s u i)
    (lim : z ≤ 72) (step : Steps im t (z-12) z u)
    (bnd : Filling d m n l r i es u b)
    (rec' : FillRun im pc d ends m n l r i k x es fuel u b) :
    Amt im t (fillP m (nextP (htCtx d.layer d.tree ends) l (k-1) (2*x))
      (nextP (htCtx d.layer d.tree ends) r (k-1) (2*x+1)) fuel b)
      (192*(Z.most l+Z.most r-(Z.have' a.l+Z.have' a.r))+max (Z.fz l) (Z.fz r)-fee)
      (fun w y c q => FillPost pc d m n l r i es s a w y (12+(fee+c)) (calls+q)) := by
  have ml := Z.Even.mostZ bnd.even.2.2.2.1
  have mr := Z.Even.mostZ bnd.even.2.2.2.2
  unfold FillRun at rec'
  refine (Amt.steps (k1 := 72) (K := 192*(Z.most l+Z.most r-(Z.have' b.l+Z.have' b.r))+12+
    max (Z.fz l) (Z.fz r)) step (by omega) lim (rec'.mono le_rfl ?_)).mono
    (by omega) (fun _ _ _ _ _ g => g)
  rintro w y c q _ ⟨ft,ot,st,ct,budget⟩
  refine ⟨fixed.trans ft,far.trans ot,st,by omega,?_⟩
  split at budget <;> rename_i eq
  · rw [if_pos eq]
    exact ⟨by have := budget.1; omega,budget.2⟩
  · rw [if_neg eq]
    exact ⟨by have := budget.1; omega,budget.2⟩

theorem fill_left (hc : WalkW im pc ra xp) (back : LoopBack im pc)
    {ends : List (List Node)} {m n k x fuel : Nat} {l r : Tr} {es : List PEnt} {a : HalfP}
    (h : d.Valid) (hd : WalkPlan.Descriptors d s ends) (rows : Rows d s ends (.join m n l r) i k x)
    (hp : s.pc = pc) (node : Here s i) (f : Filling d m n l r i es s a)
    (root : i = 1 → es = []) (base : s.getReg .x22 = 0x1000)
    (m135 : s.getReg .x23 = 135) (sp : 0xf91000 ≤ (s.getReg .x2).toNat) (ra1 : s.getReg .x1 = ra)
    (tree : s.getMem 0x1008 = BitVec.ofNat 64 d.tree)
    (empty : a.q = []) (side : a.s%2 = 0)
    (lt : countAt s (stateAddr (2*i+a.s%2)) < d.capacity (2*i+a.s%2))
    (next : NextOKW im pc ra d ends l (2*i) (k-1) (2*x))
    (rec' : ∀ (u : MachineState) (b : HalfP), b.s = a.s+1 → u.pc = pc → Here u i →
      Fixed d s u → Filling d m n l r i es u b → FillRun im pc d ends m n l r i k x es fuel u b) :
    FillRun im pc d ends m n l r i k x es (fuel+1) s a := by
  obtain ⟨u,run,reg,mem,exit⟩ := dispatch_run hc s hp hd rows.1 rows.2.1 node f.tree.2.2.1
  simp only [if_neg (not_not.mpr empty),if_pos lt] at run exit
  simp only [side,Nat.add_zero] at exit
  have fix := Fixed.dispatch (d := d) mem reg
  have fu := f.same h rows mem
  have il := rows.1
  have ih := rows.2.1
  obtain ⟨rl,rr⟩ := rows.2.2.2.2.2.2.2
  obtain ⟨al,ar⟩ := f.tree.2.2.2.2
  obtain ⟨el,er⟩ := f.even.2.2.2
  obtain ⟨xl,xr⟩ := f.refs.2.2
  have eq := (al.saved rl el).1
  rw [side,Nat.add_zero,eq,rl.cap] at lt
  rw [eq,← mem] at exit
  have child := next u a.l (fix.descriptors hd) (fix.rows rl) exit.2.1 exit.1
    exit.2.2.1 exit.2.2.2 ((fix.regs _ (by decide)).trans base)
    ((fix.regs _ (by decide)).trans m135) (by rw [fix.regs _ (by decide)]; exact sp) ((fix.regs _ (by decide)).trans ra1) (fix.tree.trans tree) fu.tree.2.2.2.2.1 el xl lt
  have ml := Z.Even.mostZ el
  have mr := Z.Even.mostZ er
  unfold FillRun
  rw [fillP,if_neg (by simp [empty]),if_pos side,
    show ∀ v w : Nat, v+12+w = 12+(v+w) from fun v w => by omega]
  refine Amt.steps run le_rfl le_rfl (Amt.bind child (by omega) ?_)
  rintro t ⟨ok,b⟩ cost calls le ⟨fixed,far,eb,ib,num,exit⟩
  dsimp only at eb ib num exit
  have ff := fix.trans fixed
  have out : Outside d s t (2*i) := Outside.trans (fun _ _ _ _ => Unchanged.same mem) far
  have up : Outside d s t i := out.up (e := 0) (by decide)
  have g := out i il ih (fun sub => by have := sub.geZ; omega)
  have gr := g.child (2*i+1) (by omega) le_rfl
  have sib := ar.frame h rr er xr (fun j sub hi =>
    out j (by have := sub.geZ; omega) hi (fun z => Sub.neZ il z sub)) gr.1 gr.2
  have move (v : PSt) (a1 : v.es = a.l.es) (a2 : TreeAt d t l (2*i) v)
      (a3 : Even l v) (a4 : Indexed v) : Filling d m n l r i es t ⟨v,a.r,a.s,[]⟩ :=
    f.change h rows root empty ff up g (congrArg List.length a1) rfl a3 er a4 xr a2 sib a1 rfl
  cases ok with
  | false =>
    simp only [Bool.false_eq_true,if_false] at exit ⊢
    obtain ⟨bill,pt,len,at'⟩ := exit
    refine Amt.pure ⟨ff,up,?_,by dsimp only; omega,?_⟩
    · simpa only [empty] using move b len at' eb ib
    · simp only [Bool.false_eq_true,if_false]
      exact ⟨by omega,pt,empty⟩
  | true =>
    simp only [if_true] at exit ⊢
    obtain ⟨bill,pt,here,v,e,rfl,len,ready,at',ev,idx⟩ := exit
    obtain ⟨w,z,lim,step,pw,hw,fw,ow,st⟩ :=
      (move v len at' ev idx).left hc back h (ff.descriptors hd) (ff.rows rows) root side pt
        (by rw [ff.regs _ (by decide)]; exact sp) ((ff.regs _ (by decide)).trans ra1) here ready eb ib
    have fx := ff.trans fw
    exact fill_resume (a := a) bill (by simp only; omega)
      fx (up.trans ow) lim step st (rec' w _ rfl pw hw fx st)

theorem fill_right (hc : WalkW im pc ra xp) (back : LoopBack im pc)
    {ends : List (List Node)} {m n k x fuel : Nat} {l r : Tr} {es : List PEnt} {a : HalfP}
    (h : d.Valid) (hd : WalkPlan.Descriptors d s ends) (rows : Rows d s ends (.join m n l r) i k x)
    (hp : s.pc = pc) (node : Here s i) (f : Filling d m n l r i es s a)
    (root : i = 1 → es = []) (base : s.getReg .x22 = 0x1000)
    (m135 : s.getReg .x23 = 135) (sp : 0xf91000 ≤ (s.getReg .x2).toNat) (ra1 : s.getReg .x1 = ra)
    (tree : s.getMem 0x1008 = BitVec.ofNat 64 d.tree)
    (empty : a.q = []) (side : a.s%2 = 1)
    (lt : countAt s (stateAddr (2*i+a.s%2)) < d.capacity (2*i+a.s%2))
    (next : NextOKW im pc ra d ends r (2*i+1) (k-1) (2*x+1))
    (rec' : ∀ (u : MachineState) (b : HalfP), b.s = a.s+1 → u.pc = pc → Here u i →
      Fixed d s u → Filling d m n l r i es u b → FillRun im pc d ends m n l r i k x es fuel u b) :
    FillRun im pc d ends m n l r i k x es (fuel+1) s a := by
  obtain ⟨u,run,reg,mem,exit⟩ := dispatch_run hc s hp hd rows.1 rows.2.1 node f.tree.2.2.1
  simp only [if_neg (not_not.mpr empty),if_pos lt] at run exit
  simp only [side] at exit
  have fix := Fixed.dispatch (d := d) mem reg
  have fu := f.same h rows mem
  have il := rows.1
  have ih := rows.2.1
  obtain ⟨rl,rr⟩ := rows.2.2.2.2.2.2.2
  obtain ⟨al,ar⟩ := f.tree.2.2.2.2
  obtain ⟨el,er⟩ := f.even.2.2.2
  obtain ⟨xl,xr⟩ := f.refs.2.2
  have eq := (ar.saved rr er).1
  rw [side,eq,rr.cap] at lt
  rw [eq,← mem] at exit
  have child := next u a.r (fix.descriptors hd) (fix.rows rr) exit.2.1 exit.1
    exit.2.2.1 exit.2.2.2 ((fix.regs _ (by decide)).trans base)
    ((fix.regs _ (by decide)).trans m135) (by rw [fix.regs _ (by decide)]; exact sp) ((fix.regs _ (by decide)).trans ra1) (fix.tree.trans tree) fu.tree.2.2.2.2.2 er xr lt
  have ml := Z.Even.mostZ el
  have mr := Z.Even.mostZ er
  unfold FillRun
  rw [fillP,if_neg (by simp [empty]),if_neg (by omega : ¬ a.s%2 = 0),
    show ∀ v w : Nat, v+12+w = 12+(v+w) from fun v w => by omega]
  refine Amt.steps run le_rfl le_rfl (Amt.bind child (by omega) ?_)
  rintro t ⟨ok,b⟩ cost calls le ⟨fixed,far,eb,ib,num,exit⟩
  dsimp only at eb ib num exit
  have ff := fix.trans fixed
  have out : Outside d s t (2*i+1) := Outside.trans (fun _ _ _ _ => Unchanged.same mem) far
  have up : Outside d s t i := out.up (e := 1) (by decide)
  have g := out i il ih (fun sub => by have := sub.geZ; omega)
  have gr := g.child (2*i) le_rfl (by omega)
  have sib := al.frame h rl el xl (fun j sub hi =>
    out j (by have := sub.geZ; omega) hi (fun z => Sub.neZ il sub z)) gr.1 gr.2
  have move (v : PSt) (a1 : v.es = a.r.es) (a2 : TreeAt d t r (2*i+1) v)
      (a3 : Even r v) (a4 : Indexed v) : Filling d m n l r i es t ⟨a.l,v,a.s,[]⟩ :=
    f.change h rows root empty ff up g rfl (congrArg List.length a1) el a3 xl a4 sib a2 rfl a1
  cases ok with
  | false =>
    simp only [Bool.false_eq_true,if_false] at exit ⊢
    obtain ⟨bill,pt,len,at'⟩ := exit
    refine Amt.pure ⟨ff,up,?_,by dsimp only; omega,?_⟩
    · simpa only [empty] using move b len at' eb ib
    · simp only [Bool.false_eq_true,if_false]
      exact ⟨by omega,pt,empty⟩
  | true =>
    simp only [if_true] at exit ⊢
    obtain ⟨bill,pt,here,v,e,rfl,len,ready,at',ev,idx⟩ := exit
    obtain ⟨w,z,lim,step,pw,hw,fw,ow,st⟩ :=
      (move v len at' ev idx).right hc back h (ff.descriptors hd) (ff.rows rows) root side pt
        (by rw [ff.regs _ (by decide)]; exact sp) ((ff.regs _ (by decide)).trans ra1) here ready eb ib
    have fx := ff.trans fw
    exact fill_resume (a := a) bill (by simp only; omega)
      fx (up.trans ow) lim step st (rec' w _ rfl pw hw fx st)

theorem fill_okW (hc : WalkW im pc ra xp) (back : LoopBack im pc)
    {ends : List (List Node)} {m n k x : Nat} {l r : Tr} (h : d.Valid)
    (left : NextOKW im pc ra d ends l (2*i) (k-1) (2*x))
    (right : NextOKW im pc ra d ends r (2*i+1) (k-1) (2*x+1)) :
    FillOKW im pc ra d ends m n l r i k x := by
  intro s es a fuel enough root hd rows hp node base m135 sp ra1 tree f
  induction fuel generalizing s a with
  | zero => exact fill_stop hc h hd rows hp node f enough (Or.inr (Or.inl rfl))
  | succ fuel ih =>
    by_cases wait : a.q ≠ []
    · exact fill_stop hc h hd rows hp node f enough (Or.inl wait)
    have empty := not_not.mp wait
    by_cases room : countAt s (stateAddr (2*i+a.s%2)) < d.capacity (2*i+a.s%2)
    · have again (u : MachineState) (b : HalfP) (step : b.s = a.s+1) (pu : u.pc = pc)
          (here : Here u i) (fx : Fixed d s u) (bnd : Filling d m n l r i es u b) :
          FillRun im pc d ends m n l r i k x es fuel u b :=
        ih u b (by omega) (fx.descriptors hd) (fx.rows rows) pu here
          ((fx.regs _ (by decide)).trans base) ((fx.regs _ (by decide)).trans m135)
          (by rw [fx.regs _ (by decide)]; exact sp) ((fx.regs _ (by decide)).trans ra1) (fx.tree.trans tree) bnd
      rcases Nat.mod_two_eq_zero_or_one a.s with side|side
      · exact fill_left hc back h hd rows hp node f root base m135 sp ra1 tree empty side room left again
      · exact fill_right hc back h hd rows hp node f root base m135 sp ra1 tree empty side room right again
    · exact fill_stop hc h hd rows hp node f enough (Or.inr (Or.inr (Nat.le_of_not_gt room)))

theorem next_okW (hc : WalkW im pc ra xp) (back : LoopBack im pc) {ends : List (List Node)}
    {k x : Nat} {l : Tr} (h : d.Valid) (il : 2 ≤ i) (loc : Located d.layer l i k x) :
    NextOKW im pc ra d ends l i k x := by
  induction l generalizing i k x with
  | tip => exact next_tip hc loc h
  | join m n l r left right =>
    obtain ⟨_,_,ll,lr⟩ := loc.join
    exact next_join hc il loc h (fill_okW hc back h (left (by omega) ll) (right (by omega) lr))

/-- Yukon K18 L1: the kept names `fill_ok`/`next_ok` for the walk's code (x1 is whatever it is). -/
theorem fill_ok (hc : CodeAt im pc walkBody) (back : LoopBack im pc)
    {ends : List (List Node)} {m n k x : Nat} {l r : Tr} (h : d.Valid)
    (left : NextOK im pc d ends l (2*i) (k-1) (2*x))
    (right : NextOK im pc d ends r (2*i+1) (k-1) (2*x+1)) :
    FillOK im pc d ends m n l r i k x :=
  fun s es a fuel enough root hd rows hp node base m135 sp tree f =>
    fill_okW (walk_w hc (s.getReg .x1)) back h left.w right.w s es a fuel enough root hd rows hp
      node base m135 sp rfl tree f

theorem next_ok (hc : CodeAt im pc walkBody) (back : LoopBack im pc) {ends : List (List Node)}
    {k x : Nat} {l : Tr} (h : d.Valid) (il : 2 ≤ i) (loc : Located d.layer l i k x) :
    NextOK im pc d ends l i k x :=
  fun s a hd rows hp node num ptr base m135 sp tree at' ev idx lt =>
    next_okW (walk_w hc (s.getReg .x1)) back h il loc s a hd rows hp node num ptr base m135 sp rfl
      tree at' ev idx lt

theorem init_tree {d : Plan} {s : MachineState} {ends : List (List Node)}
    (h : d.Valid)
    (zero : ∀ i, 1 ≤ i → i < 824 → s.getMem (BitVec.ofNat 64 (stateAddr i+24)) = 0 ∧
      s.getMem (BitVec.ofNat 64 (stateAddr i+32)) = 0)
    (clear : ∀ j < (0xdad2a0 - d.bucket 1)/8,
      s.getMem (BitVec.ofNat 64 (d.bucket 1+8*j)) = 0)
    {t : Tr} {i k x : Nat} (rows : Rows d.top s ends t i k x) : TreeAt d s t i (PSt.init t) :=
  WalkPlan.init_tree (d := d.top) h zero (fun j hj => clear j (by
    have le : d.top.clearEnd ≤ 0xdad2a0 := WalkPlan.clear_le (d := d.top) h
    change j < (d.top.clearEnd - d.bucket 1)/8 at hj
    omega)) rows

theorem Plan.put_input {d : Plan} (h : d.Valid)
    {i st : Nat} (il : 1 ≤ i) (ih : i < 412) {s : MachineState}
    {ends : List (List Node)} (hd : Descriptors d s ends)
    (row : RowAt s (stateAddr i) (d.modulus i) (d.bucket i))
    {tip : Bool} {es ds : List PEnt} {e : PEnt}
    (len : es.length = st/2) (dl : ds.length = (st+1)/2)
    (base : s.getReg .x18 = 0x40000)
    (valid : InMerkle e.v) (top : nodeHiBit e.v = 0)
    (low : s.getReg .x13 = nodeLo0 e.v) (high : s.getReg .x14 = nodeLo1 e.v)
    (left : s.getReg .x24 = BitVec.ofNat 64 (record tip es.length e).li)
    (right : s.getReg .x25 = BitVec.ofNat 64 (record tip es.length e).ri)
    (tags : (record tip es.length e).li < 65536 ∧ (record tip es.length e).ri < 65536) :
    let j := 2*i+st%2
    let k := 2*i+(1-st%2)
    es.length < d.capacity j → ds.length ≤ d.capacity k →
    s.getReg .x8 = BitVec.ofNat 64 j → s.getReg .x9 = BitVec.ofNat 64 (stateAddr j) →
    countAt s (stateAddr j) = es.length → Saved s (d.entry j) tip es →
    Queues s (d.bucket i) (d.modulus i) (st%2) (d.entry j) es es.length →
    Queues s (d.bucket i) (d.modulus i) (1-st%2) (d.entry k) ds ds.length →
    PutInput s i st (d.modulus i) (d.bucket i) (d.entry j) (d.entry k) tip es ds e :=
  WalkPlan.put_input (d := d.top) h il ih hd row len dl base valid top low high left right tags

theorem Plan.bucket_room {p : Plan} (h : p.Valid) {i : Nat} (il : 1 ≤ i) (ih : i < 412) :
    p.bucket 1 ≤ p.bucket i ∧ p.bucket i+8*p.modulus i ≤ 0xdad2a0 :=
  WalkPlan.bucket_room (d := p.top) h il ih

theorem Plan.entry_room {p : Plan} (h : p.Valid) {i : Nat} (il : 2 ≤ i) (ih : i < 824) :
    p.entry i+24*p.capacity i ≤ p.bucket 1 :=
  WalkPlan.entry_room (d := p.top) h il ih

end ShrincsGolfCandidate.S2769.Machine.Sr.Packed
