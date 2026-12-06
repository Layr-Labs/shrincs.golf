import ShrincsGolfCandidate.Caps2833.PacketLowSeven
import ShrincsGolfCandidate.Caps2833.KeygenRodata
import ShrincsGolfCandidate.Caps2833.PacketSetupKeygenCode

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.KG.Caps
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketLayout
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
set_option exponentiation.threshold 16384

private def off (id : Fin 43) : Nat := (#[44,60,340,344,348,352,356,360,364,368,372,376,380,384,388,392,396,400,404,408,412,416,420,708,712,716,720,724,728,732,736,740,744,748,752,756,760,764,768,772,776,780,784] : Array Nat).getD id.val 0
private def wide (id : Fin 43) : Word := (#[90194313237,85899345941,227633266688,227633266741,227633266741,227633266741,227633266741,227633266741,227633266741,227633266741,227633266741,227633266741,227633266741,227633266741,227633266741,227633266741,227633266741,223338299445,223338299445,223338299444,223338299444,223338299444,223338299444,279172874240,279172874305,279172874305,279172874305,279172874305,279172874305,279172874305,279172874305,279172874305,279172874305,279172874305,279172874305,279172874305,279172874305,279172874305,279172874305,279172874305,279172874305,279172874305,65] : Array Word).getD id.val 0
private def narrow (id : Fin 43) : BitVec 32 := (#[21,20,53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,53,52,52,52,52,52,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65,65] : Array (BitVec 32)).getD id.val 0
private def address (off : Nat) : Word := 0xfffc40#64+BitVec.ofNat 64 off
private def wordOff (id : Fin 43) := 8*(off id/8)
private def base (id : Fin 43) := address (wordOff id)

private theorem byteImage : ∀ id : Fin 43,∀ j : Fin 8,
    octet keygenDataChunks (wordOff id+j.val) = (wide id).extractLsb' (8*j.val) 8 :=by decide +kernel
private theorem locations : ∀ id : Fin 43,
    wordOff id+8≤960 ∧ (base id).toNat%8=0 ∧ (base id).toNat+8<2^64 ∧
    alignToDword (address (off id))=base id ∧ extractWord32 (wide id) (byteOffset (address (off id))/4)=narrow id :=by decide +kernel
private theorem tableWord (sk : SecretKey) (id : Fin 43) : (KeygenState.start sk).getMem (base id)=wide id :=by
  obtain ⟨len,align,noWrap,_,_⟩:=locations id
  have p := getMem_of_getByte (KeygenState.start sk) (base id) (n:=8) (wide id) align noWrap (by
    intro j hj
    have room : wordOff id+j<960:=by omega
    change (KeygenState.start sk).getByte ((0xfffc40#64+BitVec.ofNat 64 (wordOff id))+BitVec.ofNat 64 j)=_
    rw [BitVec.add_assoc,←BitVec.ofNat_add,KeygenState.rodata sk _ room,keygen_data_at]
    exact byteImage id ⟨j,hj⟩) 0 (by decide)
  change (KeygenState.start sk).getMem (base id+0#64) = (wide id).extractLsb' 0 64 at p
  rw [BitVec.add_zero] at p
  exact p.trans (by apply BitVec.eq_of_getLsbD_eq;intro i hi;simp [BitVec.getLsbD_extractLsb',hi])

private theorem slot (sk : SecretKey) (id : Fin 43) :
  (KeygenState.start sk).getWord32 (address (off id))=narrow id :=by
  rw [MachineState.getWord32,(locations id).2.2.2.1,tableWord];exact (locations id).2.2.2.2

structure TopTable (s : MachineState) : Prop where
  deepLength : s.getWord32 0xfffc6c#64=21#32
  shortLength : s.getWord32 0xfffc7c#64=20#32
  deepCap (j : Fin 21) : s.getWord32 (0xfffd94#64+BitVec.ofNat 64 (4*j.val))=BitVec.ofNat 32 (if j.val<16 then 53 else 52)
  shortCap (j : Fin 20) : s.getWord32 (0xffff04#64+BitVec.ofNat 64 (4*j.val))=65#32

private def deep (j : Fin 21) : Fin 43:=⟨j.val+2,by have:=j.isLt;omega⟩
private def short (j : Fin 20) : Fin 43:=⟨j.val+23,by have:=j.isLt;omega⟩
private theorem deepWords : ∀ j : Fin 21, address (off (deep j))=0xfffd94#64+BitVec.ofNat 64 (4*j.val) ∧
    narrow (deep j)=BitVec.ofNat 32 (if j.val<16 then 53 else 52) :=by decide +kernel
private theorem shortWords : ∀ j : Fin 20, address (off (short j))=0xffff04#64+BitVec.ofNat 64 (4*j.val) ∧
    narrow (short j)=65#32 :=by decide +kernel

theorem loaded (sk : SecretKey) : TopTable (KeygenState.start sk) where
  deepLength := slot sk 0
  shortLength := slot sk 1
  deepCap j := by simpa only [(deepWords j).1,(deepWords j).2] using slot sk (deep j)
  shortCap j := by simpa only [(shortWords j).1,(shortWords j).2] using slot sk (short j)

theorem TopTable.congr {s t : MachineState} (h : TopTable s) (same : ∀ a : Word,0xfffc40≤a.toNat→t.getMem a=s.getMem a) : TopTable t :=by
  have transfer (p : Word) (whereAt : 0xfffc40≤(alignToDword p).toNat) : t.getWord32 p=s.getWord32 p :=by
    unfold MachineState.getWord32;rw [same _ whereAt]
  refine ⟨(transfer _ (by decide)).trans h.deepLength,(transfer _ (by decide)).trans h.shortLength,?_,?_⟩
  · intro j;apply Eq.trans (transfer _ _) (h.deepCap j)
    have f : ∀ j : Fin 21,0xfffc40≤(alignToDword (0xfffd94#64+BitVec.ofNat 64 (4*j.val))).toNat:=by decide +kernel
    exact f j
  · intro j;apply Eq.trans (transfer _ _) (h.shortCap j)
    have f : ∀ j : Fin 20,0xfffc40≤(alignToDword (0xffff04#64+BitVec.ofNat 64 (4*j.val))).toNat:=by decide +kernel
    exact f j

#print axioms loaded
#print axioms TopTable.congr
end ShrincsGolfCandidate.Caps2833.KG.Caps
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.Rom
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketLayout PacketModel
set_option autoImplicit false
set_option maxHeartbeats 320000

theorem byte_at (sk : SecretKey) (off length v : Nat) (room : off+length≤960)
    (bytes : ∀ i<length,octet keygenDataChunks (off+i)=natByte v i) (j : Fin length) :
  (KeygenState.start sk).getByte ((0xfffc40#64+BitVec.ofNat 64 off)+BitVec.ofNat 64 j.val)=natByte v j.val :=by
  have inside : off+j.val<960 :=by have:=j.isLt;omega
  rw [BitVec.add_assoc,←BitVec.ofNat_add,KeygenState.rodata _ _ inside,keygen_data_at]
  exact bytes j j.isLt

theorem magic_byte (sk : SecretKey) (j : Fin 8) :
 (KeygenState.start sk).getByte (0xffff60#64+BitVec.ofNat 64 j.val)=natByte magic j :=
  byte_at sk 800 8 magic (by decide) keygen_magic j

theorem eq_by_byte (u v : Word) (same : ∀ j : Fin 8,extractByte u j.val=extractByte v j.val) : u=v :=by
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  let j : Fin 8:=⟨i/8,by omega⟩
  have e:=congrArg (fun x : BitVec 8=>x.getLsbD (i%8)) (same j)
  simp only [extractByte_getLsbD,j,show i%8<8 from Nat.mod_lt _ (by decide),decide_true,Bool.true_and] at e
  have ij : i/8*8+i%8=i:=by omega
  simpa only [ij] using e

theorem magic_word (sk : SecretKey) : (KeygenState.start sk).getMem 0xffff60#64=BitVec.ofNat 64 magic :=by
  apply eq_by_byte;intro j
  have value : natByte magic j.val=extractByte (BitVec.ofNat 64 magic) j.val :=by fin_cases j <;> decide +kernel
  have load:=getByte_aligned_eq (KeygenState.start sk) 0xffff60#64 (by decide) 0 j j.isLt
    (by change 16777056+8*0+j.val<2^64;have:=j.isLt;omega)
  have adr : BitVec.ofNat 64 ((0xffff60#64).toNat+(8*0+j.val))=0xffff60#64+BitVec.ofNat 64 j.val :=by
    simp [BitVec.ofNat_add]
  rw [adr,magic_byte] at load
  have fixed : 0xffff60#64+BitVec.ofNat 64 (8*0)=0xffff60#64:=rfl
  rw [fixed] at load;exact load.symm.trans value

theorem threshold512 (sk : SecretKey) (j : Fin 56) : (KeygenState.start sk).getByte (0xffff68#64+BitVec.ofNat 64 j.val)=natByte (limit 512) j :=
  byte_at sk 808 56 (limit 512) (by decide) keygen_limit512 j
theorem threshold44 (sk : SecretKey) (j : Fin 48) : (KeygenState.start sk).getByte (0xffffa0#64+BitVec.ofNat 64 j.val)=natByte (limit 44) j :=
  byte_at sk 864 48 (limit 44) (by decide) keygen_limit44 j
theorem threshold296 (sk : SecretKey) (j : Fin 48) : (KeygenState.start sk).getByte (0xffffd0#64+BitVec.ofNat 64 j.val)=natByte (limit 296) j :=
  byte_at sk 912 48 (limit 296) (by decide) keygen_limit296 j

#print axioms magic_word
end ShrincsGolfCandidate.Caps2833.KG.Rom
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.Threshold
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketLayout PacketModel PacketContract
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
set_option exponentiation.threshold 16384

private def off (id : Fin 38) : Nat := (#[808,812,816,820,824,828,832,836,840,844,848,852,856,860,864,868,872,876,880,884,888,892,896,900,904,908,912,916,920,924,928,932,936,940,944,948,952,956] : Array Nat).getD id.val 0
private def wide (id : Fin 38) : Word := (#[1695175237746662011,1695175237746662011,12412791988181534945,12412791988181534945,10084387492610910315,10084387492610910315,9525650474186875697,9525650474186875697,12060966580552961848,12060966580552961848,16913689230087045674,16913689230087045674,134247555245926132,134247555245926132,1533286528368489118,1533286528368489118,16398589989861600379,16398589989861600379,3579537145463630717,3579537145463630717,17875653782825863949,17875653782825863949,13450667242473951769,13450667242473951769,254635711798,254635711798,17469260753680865144,17469260753680865144,16208689588588327860,16208689588588327860,8167807452475948328,8167807452475948328,13705333930592103392,13705333930592103392,17935228195768577224,17935228195768577224,8569801233597166643,8569801233597166643] : Array Word).getD id.val 0
private def narrow (id : Fin 38) : BitVec 32 := (#[3052247675,394688741,643827937,2890078348,3262589035,2347954430,544252721,2217863331,163024696,2808162612,11551274,3938025150,2993022708,31256944,1313583774,356996089,1526344827,3818094262,2410474365,833425937,4248046349,4161999975,2745471513,3131727511,1232641334,59,1876039544,4067379225,2992714676,3773879629,1721629992,1901715866,2366434272,3191021720,3864734920,4175870724,876835891,1995312337] : Array (BitVec 32)).getD id.val 0
private def address (off : Nat) : Word := 0xfffc40#64+BitVec.ofNat 64 off
private def wordOff (id : Fin 38) := 8*(off id/8)
private def base (id : Fin 38) := address (wordOff id)

private theorem byteImage : ∀ id : Fin 38,∀ j : Fin 8,
    octet keygenDataChunks (wordOff id+j.val) = (wide id).extractLsb' (8*j.val) 8 :=by decide +kernel
private theorem locations : ∀ id : Fin 38,
    wordOff id+8≤960 ∧ (base id).toNat%8=0 ∧ (base id).toNat+8<2^64 ∧
    alignToDword (address (off id))=base id ∧ extractWord32 (wide id) (byteOffset (address (off id))/4)=narrow id :=by decide +kernel
private theorem tableWord (sk : SecretKey) (id : Fin 38) : (KeygenState.start sk).getMem (base id)=wide id :=by
  obtain ⟨len,align,noWrap,_,_⟩:=locations id
  have p := getMem_of_getByte (KeygenState.start sk) (base id) (n:=8) (wide id) align noWrap (by
    intro j hj
    have room : wordOff id+j<960:=by omega
    change (KeygenState.start sk).getByte ((0xfffc40#64+BitVec.ofNat 64 (wordOff id))+BitVec.ofNat 64 j)=_
    rw [BitVec.add_assoc,←BitVec.ofNat_add,KeygenState.rodata sk _ room,keygen_data_at]
    exact byteImage id ⟨j,hj⟩) 0 (by decide)
  change (KeygenState.start sk).getMem (base id+0#64) = (wide id).extractLsb' 0 64 at p
  rw [BitVec.add_zero] at p
  exact p.trans (by apply BitVec.eq_of_getLsbD_eq;intro i hi;simp [BitVec.getLsbD_extractLsb',hi])

private theorem slot (sk : SecretKey) (id : Fin 38) :
  (KeygenState.start sk).getWord32 (address (off id))=narrow id :=by
  rw [MachineState.getWord32,(locations id).2.2.2.1,tableWord];exact (locations id).2.2.2.2


private def group (i : Fin 3) : Nat := #[512,44,296].getD i.val 512
private def first (i : Fin 3) : Nat := #[0,14,26].getD i.val 0
private theorem cover : ∀ i:Fin 3, first i+PacketAlgorithm.boundWidth (group i)≤38 :=by decide +kernel
private def index (i : Fin 3) (j : Fin (PacketAlgorithm.boundWidth (group i))) : Fin 38 :=
  ⟨first i+j.val,by have:=cover i;have:=j.isLt;omega⟩

private theorem agrees : ∀ i:Fin 3,∀ j : Fin (PacketAlgorithm.boundWidth (group i)),
  address (off (index i j))=keygenTables (group i)+BitVec.ofNat 64 (4*j.val) ∧
  (narrow (index i j)).toNat=limit (group i)/limbBase^j.val%limbBase :=by decide +kernel

theorem loaded (sk : SecretKey) (g : Nat) (ok : g=512 ∨ g=44 ∨ g=296) :
    ThresholdAt (KeygenState.start sk) (keygenTables g) g :=by
  obtain ⟨i,gi⟩ : ∃ i : Fin 3,group i=g :=by
    rcases ok with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  subst g
  intro j hj
  let k : Fin (PacketAlgorithm.boundWidth (group i)):=⟨j,hj⟩
  have pair:=agrees i k
  have word:=slot sk (index i k)
  rw [pair.1] at word
  exact (congrArg BitVec.toNat word).trans pair.2

theorem congr (s t : MachineState) (g : Nat) (ok : g=512 ∨ g=44 ∨ g=296) (a : ThresholdAt s (keygenTables g) g)
    (same : ∀ x:Word,0xfffc40≤x.toNat→t.getMem x=s.getMem x) : ThresholdAt t (keygenTables g) g :=by
  intro i hi
  rw [MachineState.getWord32,same]
  · exact a i hi
  · rcases ok with rfl|rfl|rfl
    <;> first | exact (by decide +kernel : ∀ j:Fin 14,0xfffc40≤(alignToDword (keygenTables 512+BitVec.ofNat 64 (4*j.val))).toNat) ⟨i,hi⟩
              | exact (by decide +kernel : ∀ j:Fin 12,0xfffc40≤(alignToDword (keygenTables 44+BitVec.ofNat 64 (4*j.val))).toNat) ⟨i,hi⟩
              | exact (by decide +kernel : ∀ j:Fin 12,0xfffc40≤(alignToDword (keygenTables 296+BitVec.ofNat 64 (4*j.val))).toNat) ⟨i,hi⟩
#print axioms loaded
#print axioms congr
end ShrincsGolfCandidate.Caps2833.KG.Threshold
end
