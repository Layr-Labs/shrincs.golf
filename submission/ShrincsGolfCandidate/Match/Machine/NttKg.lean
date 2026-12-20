-- (0ba8e4cd), keeping its K2/K3 schedule. Direct 864-byte book, short descriptors,
-- and no final generator increment. Key generation 1,688 words + 322 bytes = 7,074 bytes.
-- keygen table generator and relink its return. Keygen 7,234 bytes. Total 43,210 bytes.
-- (92501051-1e1a-4078-9655-cf3670f065b4) with its 554-word schedule and PR 1029 setup.
-- Retain the PR 1037 signer and our 10,076-byte verifier. Keygen 7,238 bytes. Total 43,346 bytes.
-- Loader lineage includes YBHM056 PR 1024, iwantaname21 PR 1027, PR 1013,
-- RKursatV PR 998 and Sikloon-btc PR 983.
-- Integrated direct book expansion by nakpolatpublic-creator, PR 1013, fa431878-b0b2-4c97-9e04-31ad896336bc.
-- Source: RKursatV, public shrincs.golf PR 998 (submission 61aa268a): key generator; adapted for direct book expansion.
-- Modified 2026-12-16 (Yukon, packed data): the key generator starts from the packed data segment (322 bytes at 0xfffeb0); the book is compared with the unpacked region by a kernel evaluation.
import ShrincsGolfCandidate.Match.Machine.TreeAll
import ShrincsGolfCandidate.Match.Machine.KgLoad

/-! # Key generation from a compact book and fold table -/
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Keygen

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795 (Node)
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Img ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.TreeT (cost_steps cost_add steps_run)
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Machine.RodInit (dataSt load_ne load_word load_bytes seed_lo seed_hi len_bytes)
open Ntt.Pass (w)
open Fold91
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

def bootTree (tail : List (BitVec 32)) (extra : List Byte) : Image :=
  KgLoad.program (treeImage tail extra) extra

variable (tail : List (BitVec 32)) (extra : List Byte)

theorem kg_code_words : (treeImage tail extra).code.length = 458+tail.length := by
  simp only [treeImage,image,List.length_append,List.length_cons,Ntt.code_length,
    leaf_length6,
    show startCode.length = 115 by rfl,show foldSetup.length = 21 by rfl,
    show foldHeader.length = 2 by rfl,show foldNext.length = 2 by rfl,
    show kgMid.length = 35 by rfl]
  omega

theorem kg_boot_data (he : extra.length = 864) :
    (bootTree tail extra).data.length = 322 ∧ dataBase (bootTree tail extra) = 0xfffeb0 ∧
      dataBase (treeImage tail extra) = 0xfed310 := by
  have len : (bootTree tail extra).data.length = 322 := LzKg.data_length
  have prev : (treeImage tail extra).data.length = 77040 := by
    simp only [treeImage,image,List.length_append,List.length_replicate,Ntt.data_length,table_size,he]
  refine ⟨len,?_,?_⟩
  · rw [dataBase,len]; rfl
  · rw [dataBase,prev]; rfl

theorem kg_boot_size : (bootTree tail extra).byteSize = 2934 + 4*tail.length := by
  have h : (bootTree tail extra).code.length = 458+tail.length+136+26+33 := by
    simp only [bootTree,KgLoad.program,List.length_cons,List.length_append,List.length_drop,
      kg_code_words,NttBoot.driver_length,FoldGen.kgGenCode_lengthShort,LzKg.stage_length]
    omega
  have n : (bootTree tail extra).data.length = 322 := LzKg.data_length
  rw [Image.byteSize,h,n]
  omega

theorem kg_pad (he : extra.length = 864) (sub : Submission) (sk : SecretKey)
    (hk : sub.layout.secretKey = 0) (code : sub.image .keygen = bootTree tail extra) :
    (initialState sub .keygen sk).getMem (w (0xfed310+74616)) = 0#64 := by
  let im := bootTree tail extra
  let a := dataSt (dataBase im) im.data
  let b := a.writeBytesAsWords (w 0) (bytes sk)
  have init : initialState sub .keygen sk = b.setReg .x2 (w (dataBase im)) := by
    simp only [initialState,code,inputBuffers,hk,List.foldl_cons,List.foldl_nil]
    rfl
  obtain ⟨len,base,_⟩ := kg_boot_data tail extra he
  have p : dataBase im = 0xfffeb0 := base
  have l : im.data.length = 322 := len
  rw [init]
  let q := w (0xfed310+74616)
  change b.getMem q = _
  refine (load_ne a 0 32 _ q (len_bytes sk) (by decide) (Or.inr (by decide +revert))).trans ?_
  exact load_ne initialMachine (dataBase im) _ _ q rfl
    (by rw [p,l]; decide) (.inl (by rw [p]; decide +revert))

abbrev bootFrame : List (Nat × Nat) := (0xfed310,0x1000000)::allFrame

/-- The initial state of the key generator with the packed data segment: the data words, zero
words from address 32 up to the data segment and above its last byte, and the seed words. -/
theorem kg_read_packed {im : Image} (sub : Submission) (sk : SecretKey)
    (hk : sub.layout.secretKey = 0) (code : sub.image .keygen = im)
    (hb : dataBase im = 0xfffeb0) (hl : im.data.length = 322) :
    let s := initialState sub .keygen sk
    s.pc = 0x1000 ∧ s.getReg .x2 = w 0xfffeb0 ∧ DataAt im.data 0xfffeb0 s ∧
      (∀ q : Word, 32 ≤ q.toNat → (q.toNat < 0xfffeb0 ∨ 0xfffff2 ≤ q.toNat) →
        s.getMem q = 0#64) ∧
      s.getMem 16 = (S2795.skSeedOf sk).extractLsb' 0 64 ∧
      s.getMem 24 = (S2795.skSeedOf sk).extractLsb' 64 64 := by
  let a := dataSt 0xfffeb0 im.data
  let b := a.writeBytesAsWords (w 0) (bytes sk)
  have init : initialState sub .keygen sk = b.setReg .x2 (w 0xfffeb0) := by
    have h0 : initialState sub .keygen sk =
        ((initialMachine.writeBytesAsWords (w (dataBase im)) im.data).writeBytesAsWords
          (w 0) (bytes sk)).setReg .x2 (w (dataBase im)) := by
      simp only [initialState,code,inputBuffers,hk,List.foldl_cons,List.foldl_nil]
    rwa [hb] at h0
  have keep (q : Word) (hq : 32 ≤ q.toNat) : b.getMem q = a.getMem q :=
    load_ne a 0 32 _ q (len_bytes sk) (by decide) (Or.inr hq)
  dsimp only
  rw [init]
  refine ⟨?_,MachineState.getReg_setReg_eq (by decide),?_,?_,
    (load_bytes a 0 sk rfl (by decide) 2 (by decide)).trans (seed_lo sk),
    (load_bytes a 0 sk rfl (by decide) 3 (by decide)).trans (seed_hi sk)⟩
  · simp only [b,a,dataSt,MachineState.pc_setReg,MachineState.pc_writeBytesAsWords]; rfl
  · intro j hj
    exact (keep (w (0xfffeb0+8*j)) (by rw [w,bv_ofNat_toNat_of_lt (by omega)]; omega)).trans
      (load_word im.data j 0xfffeb0 initialMachine (by omega) hj)
  · intro q lo hi
    exact (keep q lo).trans ((load_ne initialMachine 0xfffeb0 322 im.data q hl (by decide)
      (hi.elim .inl (fun h => .inr (by omega)))).trans rfl)

theorem kg_boot_leaves (sub : Submission) (sk : SecretKey) (hk : sub.layout.secretKey = 0)
    (code : sub.image .keygen = bootTree tail extra)
    (he : extra.length = 864) (ht : tail.length = 1031)
    (hm : Lz.bytesMatch extra Lz.kgLzOut 0 = true) :
    let im := bootTree tail extra
    let s := initialState sub .keygen sk
    SimRun im s (htLeavesM (S2795.skSeedOf sk) 3 0 none) (KgLoad.steps+leafSteps) fun t lv c =>
      t.pc = 0x1728 ∧ t.getReg .x2 = w 0xfed310 ∧ MemEqOutside bootFrame s t ∧ DataAt extra 0xfff690 t ∧
        Ends t lv.1 ∧ Cost c (KgLoad.cycles+leafOwn) leafBlocks := by
  obtain ⟨len,base,old⟩ := kg_boot_data tail extra he
  obtain ⟨pc,sp,data,zeros,lo,hi⟩ := kg_read_packed sub sk hk code base len
  have pairs : zeroPairs (initialState sub .keygen sk) := by
    intro n hn h
    have e : (w n).toNat = n := bv_ofNat_toNat_of_lt (by omega)
    exact zeros (w n) (by omega) (.inl (by omega))
  have hc : (treeImage tail extra).code.length = 1489 := by rw [kg_code_words,ht]
  have al : extra.length%16 = 0 := by rw [he]
  have room : extra.length ≤ MAX_PROGRAM_BYTES := by rw [he]; decide
  obtain ⟨a,m,y,sa,hm,hy,ap,asp,da,abook,am⟩ :=
    KgLoad.startup (im:=treeImage tail extra) (pre:=extra) hc he pc sp
      (kg_pad tail extra he sub sk hk code) data
      (fun q lo hi => zeros q (by omega) hi) hm
  have read : DataAt (treeImage tail extra).data (dataBase (treeImage tail extra)) a := by
    rw [old]
    change DataAt (((Ntt.data ++ List.replicate 8 0) ++ extra) ++ paddedFoldTable (row91 3)) _ _
    rw [List.append_assoc]
    exact da
  have fold := keygen_fold_table (pre:=startCode++foldSetup++foldHeader)
    (post:=foldNext++(kgMid++tail)) (extra:=extra) al room read
  have addr := (data_layout tail extra al room).1
  rw [old] at addr
  have hnt : DataAt Ntt.data 0xfed310 a := by
    intro i hi
    have h := da i (by simp only [List.length_append]; omega)
    rw [List.append_assoc,Machine.drop_take_left (by rw [Ntt.data_length] at hi ⊢; omega)] at h
    exact h
  have low (q : Word) (hq : q.toNat < 0x100000) :
      a.getMem q = (initialState sub .keygen sk).getMem q :=
    am q (by simp; omega)
  have z : zeroPairs a := by
    intro n hn h
    exact (low (w n) (by rw [w,bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (pairs n hn h)
  obtain ⟨_,start,lk,_⟩ := tree_link tail extra (by rw [ht]; decide)
  let im := bootTree tail extra
  have body : FoldLink im :=
    ⟨KgLoad.code_at lk.setup (by decide),KgLoad.code_at lk.header (by decide),
     KgLoad.code_at lk.body (by decide),KgLoad.code_at lk.tail (by decide),
     KgLoad.code_at lk.skip (by decide),
     ⟨KgLoad.code_at lk.bodies.pre (by decide),KgLoad.code_at lk.bodies.head (by decide),
      KgLoad.code_at lk.bodies.body (by decide)⟩⟩
  have core : CodeAt im 0x1004 Ntt.code :=
    KgLoad.code_at (keygen_ntt_code (startCode++foldSetup++foldHeader) (foldNext++(kgMid++tail)) extra)
      (by decide)
  have run := leaves_run core (KgLoad.code_at start (by decide)) body addr hnt fold z ap asp _
    ((low _ (by decide)).trans lo) ((low _ (by decide)).trans hi)
  refine steps_run sa (run.conseq le_rfl ?_) (Nat.add_le_add_right hm _)
  rintro t lv c ⟨tp,tsp,tm,ends,k⟩ _
  refine ⟨tp,tsp,?_,?_,ends,?_⟩
  · intro q hq
    exact (tm q (fun r hr => hq r (List.mem_cons_of_mem _ hr))).trans
      (am q (by simpa only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
        using (hq _ (List.mem_cons_self ..))))
  · intro i hi
    refine (tm _ ?_).trans (abook i hi)
    simp only [allFrame,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  · have byCost : Cost {steps:=m,cycles:=y,blocks:=0,calls:=0} KgLoad.cycles 0 :=
      ⟨by simpa using hy,le_rfl⟩
    simpa only [Nat.zero_add] using cost_add byCost k

end ShrincsGolfCandidate.S2769.Machine.Survive.Keygen
