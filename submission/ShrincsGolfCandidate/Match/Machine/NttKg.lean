-- Modified 2026-12-16. Relocate keygen startup after sharing the fallback sorter.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- PiHiker, 2026-12-16. The key generator reconstructs its book and fold descriptors in place.
-- Key generation shares one pair of chain walks, layer 3 only.
-- Modified 2026-12-16 by PiHiker. Start from the book and descriptors of @prasincs PR 982, then regenerate the NTT table.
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

theorem kg_code_words : (treeImage tail extra).code.length = 610+tail.length := by
  simp only [treeImage,image,List.length_append,List.length_cons,Ntt.code_length,
    Trace.Compact.KLeaf.code_length,
    show startCode.length = 115 by rfl,show foldSetup.length = 22 by rfl,
    show foldHeader.length = 2 by rfl,show foldNext.length = 4 by rfl]
  omega

theorem kg_boot_data (he : extra.length = 864) :
    (bootTree tail extra).data.length = 384 ∧ dataBase (bootTree tail extra) = 0xfffe80 ∧
      dataBase (treeImage tail extra) = 0xfed310 := by
  have len : (bootTree tail extra).data.length = 384 := KgTape.disk_len
  have prev : (treeImage tail extra).data.length = 77040 := by
    simp only [treeImage,image,List.length_append,List.length_replicate,Ntt.data_length,table_size,he]
  refine ⟨len,?_,?_⟩
  · rw [dataBase,len]; rfl
  · rw [dataBase,prev]; rfl

theorem kg_boot_size : (bootTree tail extra).byteSize = 3664 + 4*tail.length := by
  have h : (bootTree tail extra).code.length = 610+tail.length+136+43+31 := by
    simp only [bootTree,KgLoad.program,List.length_cons,List.length_append,List.length_drop,
      kg_code_words,NttBoot.driver_length,FoldGen.kgGenCode_length,KgTape.code_len]
    omega
  have n : (bootTree tail extra).data.length = 384 := KgTape.disk_len
  rw [Image.byteSize,h,n]
  omega

theorem kg_pad (he : extra.length = 864) (sub : Submission) (sk : SecretKey)
    (hk : sub.layout.secretKey = 0) (code : sub.image .keygen = bootTree tail extra) :
    ∀ i : Nat, 0xfed310 ≤ i → i < 0xfffe80 →
      (initialState sub .keygen sk).getMem (w i) = 0#64 := by
  intro i li ui
  let im := bootTree tail extra
  let a := dataSt (dataBase im) im.data
  let b := a.writeBytesAsWords (w 0) (bytes sk)
  have init : initialState sub .keygen sk = b.setReg .x2 (w (dataBase im)) := by
    simp only [initialState,code,inputBuffers,hk,List.foldl_cons,List.foldl_nil]
    rfl
  obtain ⟨len,base,_⟩ := kg_boot_data tail extra he
  have p : dataBase im = 0xfffe80 := base
  have l : im.data.length = 384 := len
  rw [init]
  let q := w i
  have eq : q.toNat = i := bv_ofNat_toNat_of_lt (by omega)
  change b.getMem q = _
  refine (load_ne a 0 32 _ q (len_bytes sk) (by decide) (Or.inr (by omega))).trans ?_
  exact load_ne initialMachine (dataBase im) _ _ q rfl
    (by rw [p,l]; decide) (.inl (by rw [p]; omega))

abbrev bootFrame : List (Nat × Nat) := (0xfed310,0x1000000)::allFrame

theorem kg_boot_leaves (sub : Submission) (sk : SecretKey) (hk : sub.layout.secretKey = 0)
    (code : sub.image .keygen = bootTree tail extra)
    (he : extra.length = 864) (ht : tail.length = 1081)
    (hm : Lz.bytesMatch (extra ++ FoldGen.kgDesc) KgTape.expanded 0 = true) :
    let im := bootTree tail extra
    let s := initialState sub .keygen sk
    SimRun im s (htLeavesM (S2795.skSeedOf sk) 3 0 none) (KgLoad.steps+leafSteps) fun t lv c =>
      t.pc = 0x1988 ∧ t.getReg .x2 = w 0xfed310 ∧ MemEqOutside bootFrame s t ∧ DataAt extra 0xfff690 t ∧
        Ends t lv.1 ∧ Cost c (KgLoad.cycles+leafOwn) leafBlocks := by
  obtain ⟨len,base,old⟩ := kg_boot_data tail extra he
  have bound : dataBase (bootTree tail extra)+(bootTree tail extra).data.length = MEMORY_BYTES := by
    rw [base,len]; rfl
  obtain ⟨pc,sp,data,pairs,lo,hi⟩ := read_initial sub sk hk code bound (by rw [base]; decide)
  rw [base] at sp data
  have hc : (treeImage tail extra).code.length = 1691 := by rw [kg_code_words,ht]
  have al : extra.length%16 = 0 := by rw [he]
  have room : extra.length ≤ MAX_PROGRAM_BYTES := by rw [he]; decide
  obtain ⟨a,m,y,sa,hm,hy,ap,asp,da,abook,am⟩ :=
    KgLoad.startup (im:=treeImage tail extra) (pre:=extra) hc he pc sp hm
      (fun q lo hi => kg_pad tail extra he sub sk hk code q (by omega) hi)
      (kg_pad tail extra he sub sk hk code _ (by decide) (by decide)) data
  have read : DataAt (treeImage tail extra).data (dataBase (treeImage tail extra)) a := by
    rw [old]
    change DataAt (((Ntt.data ++ List.replicate 8 0) ++ extra) ++ paddedFoldTable (row91 3)) _ _
    rw [List.append_assoc]
    exact da
  have fold := keygen_fold_table (pre:=startCode++foldSetup++foldHeader)
    (post:=foldNext++tail) (extra:=extra) al room read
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
     KgLoad.code_at lk.body (by decide),KgLoad.code_at lk.tail (by decide)⟩
  have core : CodeAt im 0x1004 Ntt.code :=
    KgLoad.code_at (keygen_ntt_code (startCode++foldSetup++foldHeader) (foldNext++tail) extra)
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
