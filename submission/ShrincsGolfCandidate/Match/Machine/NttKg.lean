-- Modified 2026-12-19 (Yukon, keygen+signer K1L): the keygen tail moves by -324 (tree tail 954 words).
-- Modified 2026-12-19 (Yukon, keygen KD): the packed data segment is KD's 232 bytes at 0xffff10; the book is checked by `LzKg.kdOk`; boot image 2,840 bytes + 4 per tail word.
-- Modified 2026-12-19 (Yukon, keygen K3): the keygen fallback's left entry load, `addi x4,x15,0` and full-width reduction (row loop 0x250c, bucket build 0x230c on the K2 image) become calls (`jal x1`) of one 23-word body `leftBodyK` after the row loop's `rowBodyK`, in keygen-only copies (`batchBuildCodeK`, `batchHeadUseCodeK`, `rowsCodeK`); the signer keeps the shared definitions; keygen 7,217 -> 7,145 bytes (-72).
-- Modified 2026-12-19 (Yukon, keygen K2): the keygen schedule's two `rowMarks` copies (0x2498, 0x2594) become calls (mode word + `jal x1`) of one body after the row loop's exit jump, in keygen-only copies of the row loop (section RowsLoopK); the signer's copy of the schedule keeps the shared definitions; keygen PCs from 0x25fc on move down by 88 bytes; keygen 7,305 -> 7,217 bytes (-88).
-- Modified 2026-12-18 (Yukon, merge M8: RKursatV's keygen fs cut from PR 1029 (b9562a43); RKursatV's keygen u18 cut from PR 1029 (b9562a43); RKursatV's keygen sch cut from PR 1029 (b9562a43); RKursatV's keygen ord cut from PR 1029 (b9562a43); RKursatV's keygen dfr cut from PR 1029 (b9562a43)): the keygen tree image is 1,533 words (fold set-up 21 words at 0x15a8, schedule tail 1,075 words), the NTT driver at 0x27f4; with M7's 23-word stage and 41-word glue the boot tree is 3,005 + 4 * tail bytes. RKursatV's header lines of the five cuts follow M7's.
-- Modified 2026-12-18 (Yukon, short keygen decoder in the fall-through stage): YBHM056's 19-word one-byte-distance decoder and packed stream (PR 1024, 4c9c375c; shared limit setup after mdvillagra fb3613be) replace the 26-word loop of the stage at 0x2a34, which keeps its four setup words and still falls through into the glue, now at 0x2a90; keygen 7,337 bytes, total 45,001 bytes.
-- Modified 2026-12-18 (Yukon, keygen inline): the unpacking stage now sits at 0x2a34 and falls through into the glue; the glue runs the table generator body inline and resets sp itself (no jal/ret); keygen 7,365 bytes, total 47,901 bytes.
-- Modified 2026-12-18 (Yukon, keygen setup): the unpacking stage derives a1 and sp from a2 = 2^24; four setup words, keygen 7,377 bytes, total 47,913 bytes.
-- Modified 2026-12-18 (Yukon, keygen dfr): the keygen ascent sets the default prefix counts before its parent test, so its jump over them is gone (-4 B).
-- Modified 2026-12-18 (Yukon, keygen fs): the keygen fold set-up builds x12 and x22 from x26 and x19 with one addi each; keygen PCs from 0x15ac on move down by 8 (-8 B).
-- Modified 2026-12-18 (Yukon, keygen ord): the keygen order subroutine moves after upCodeK, so arrangeCodeK's jump over it is gone (-4 B).
-- Modified 2026-12-18 (Yukon, keygen u18): the keygen schedule's ascent (upCodeK) drops its two `lui x18,0x40`; x18 already holds the node table base there (-8 B).
-- Modified 2026-12-18 (Yukon, keygen sch): two branch-over-jump pairs of the keygen schedule glue become single branches (bgeu to upCodeK, beq to the root input) (-8 B).
-- Modified 2026-12-16. Relocate keygen startup after sharing the fallback sorter.
-- Source: RKursatV, public shrincs.golf PR 998 (submission 61aa268a): key generator; taken unchanged apart from this line.
-- Modified 2026-12-17 (Yukon, keygen v7): one keygen chain loop serves both chain kinds; bit 2 of x8 skips the absorbing words of each turn.
-- Modified 2026-12-17 (Yukon, keygen v6): the two keygen chain headers share one head; bit 2 of the call base x8 picks the plain or the absorbing loop.
-- Modified 2026-12-17 (Yukon, keygen v5): the keygen leaf runs its plain and absorbing pairs in one loop; calls go through x8 and the loops stop at an end pointer in x15.
-- Modified 2026-12-17 (Yukon, keygen v4): keygen chain calls run in three counted loops; x14, x15 and x9 walk the pairs, the passes and the roots.
-- Modified 2026-12-17 (Yukon, keygen v3): keygen chains call two shared headers with jal x4; x21, x24 and x17 carry from chain to chain.
-- Modified 2026-12-17 (Yukon, keygen d72): the keygen schedule calls the selector's sorter; its duplicate copy is gone.
-- Modified 2026-12-17 (Yukon, keygen v1h): keygen chains call two shared loop bodies with jal x4.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- PiHiker, 2026-12-16. The key generator reconstructs its book and fold descriptors in place.
-- Key generation shares one pair of chain walks, layer 3 only.
-- Modified 2026-12-17 (Yukon): key generation replaced by RKursatV's PR 998 version (61aa268a); PR 998 already shares the sorter, so the sorter change above is superseded.
-- Modified 2026-12-16 by PiHiker. Start from the book and descriptors of @prasincs PR 982, then regenerate the NTT table.
-- Modified 2026-12-16 (Yukon, packed data): the key generator starts from the packed data segment (373 bytes at 0xfffe80); the book is compared with the unpacked region by a kernel evaluation.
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
    (bootTree tail extra).data.length = 232 ∧ dataBase (bootTree tail extra) = 0xffff10 ∧
      dataBase (treeImage tail extra) = 0xfed310 := by
  have len : (bootTree tail extra).data.length = 232 := LzKg.data_length
  have prev : (treeImage tail extra).data.length = 77040 := by
    simp only [treeImage,image,List.length_append,List.length_replicate,Ntt.data_length,table_size,he]
  refine ⟨len,?_,?_⟩
  · rw [dataBase,len]; rfl
  · rw [dataBase,prev]; rfl

theorem kg_boot_size : (bootTree tail extra).byteSize = 2840 + 4*tail.length := by
  have h : (bootTree tail extra).code.length = 458+tail.length+136+24+34 := by
    simp only [bootTree,KgLoad.program,List.length_cons,List.length_append,List.length_drop,
      kg_code_words,NttBoot.driver_length,FoldGen.kgGenCode_length,LzKg.stage_length]
    omega
  have n : (bootTree tail extra).data.length = 232 := LzKg.data_length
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
  have p : dataBase im = 0xffff10 := base
  have l : im.data.length = 232 := len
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
    (hb : dataBase im = 0xffff10) (hl : im.data.length = 232) :
    let s := initialState sub .keygen sk
    s.pc = 0x1000 ∧ s.getReg .x2 = w 0xffff10 ∧ DataAt im.data 0xffff10 s ∧
      (∀ q : Word, 32 ≤ q.toNat → (q.toNat < 0xffff10 ∨ 0xfffff8 ≤ q.toNat) →
        s.getMem q = 0#64) ∧
      s.getMem 16 = (S2795.skSeedOf sk).extractLsb' 0 64 ∧
      s.getMem 24 = (S2795.skSeedOf sk).extractLsb' 64 64 := by
  let a := dataSt 0xffff10 im.data
  let b := a.writeBytesAsWords (w 0) (bytes sk)
  have init : initialState sub .keygen sk = b.setReg .x2 (w 0xffff10) := by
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
    exact (keep (w (0xffff10+8*j)) (by rw [w,bv_ofNat_toNat_of_lt (by omega)]; omega)).trans
      (load_word im.data j 0xffff10 initialMachine (by omega) hj)
  · intro q lo hi
    exact (keep q lo).trans ((load_ne initialMachine 0xffff10 232 im.data q hl (by decide)
      (hi.elim .inl (fun h => .inr (by omega)))).trans rfl)

theorem kg_boot_leaves (sub : Submission) (sk : SecretKey) (hk : sub.layout.secretKey = 0)
    (code : sub.image .keygen = bootTree tail extra)
    (he : extra.length = 864) (ht : tail.length = 954)
    (hm : LzKg.kdOk extra FoldGen.kgDesc = true) :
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
  have hc : (treeImage tail extra).code.length = 1412 := by rw [kg_code_words,ht]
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
