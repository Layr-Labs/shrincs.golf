-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.Upstream.Rv64Machine
import ShrincsGolfCandidate.CamusA156.Scheme.Images.Verify
import ShrincsGolfCandidate.CamusA156.Scheme.Security.ControlSuccs
import ShrincsGolfCandidate.CamusA156.Scheme.Security.TraceUniform
import ShrincsGolfCandidate.CamusA156.Scheme.Security.CodecMachine
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.SamplingFiber
import ShrincsGolfCandidate.CamusA156.Scheme.Security.EarlyFalling
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.PinsChronology
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 32768
section
namespace A156.DirectMeter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Control
structure Ticket where
 site : Nat
 fee : Nat
 limit : Nat
def ceiling (ts : List Ticket):=(ts.map fun t=>t.fee * t.limit).sum
def debit (ts : List Ticket) (pc : Nat) :=
 (ts.map fun t=>if pc=t.site then t.fee else 0).sum
def Bounded (ts : List Ticket) (seen : List Nat) : Prop :=
 ∀ t ∈ ts,seen.count t.site ≤ t.limit
theorem regroup (ts : List Ticket) (seen : List Nat) :
  (seen.map (debit ts)).sum=(ts.map fun t=>t.fee * seen.count t.site).sum:=by
 induction seen with
 | nil=>simp
 | cons p seen ih =>
  simp only [List.map_cons,List.sum_cons,ih,List.count_cons,Nat.mul_add,
   List.sum_map_add,mul_ite,mul_one,mul_zero,beq_iff_eq]
  exact Nat.add_comm _ _
theorem charge_le (ts : List Ticket) (seen : List Nat) (h : Bounded ts seen) :
  (seen.map (debit ts)).sum ≤ ceiling ts:=by
 rw [regroup]
 exact List.sum_le_sum fun t ht=>Nat.mul_le_mul_left t.fee (h t ht)
abbrev Pot:=BitVec 64→ Nat
def guard (pc next : BitVec 64) (w : BitVec 32) : Bool :=
 (next != 4108) || ((pc == 4104) && (w == 0x00100293))
def instruction (φ : Pot) (ts : List Ticket) (pc : BitVec 64) (w : BitVec 32)
  (i : Instruction) : Bool :=
 decide (1 ≤ φ pc) &&
  match i with
  | .base .ECALL =>
   pc == 4108 || (pc+4 != 4108 && decide (φ (pc+4) ≤ φ pc + debit ts pc.toNat + 73))
  | _ =>
   match succs pc i with
   | none=>false
   | some xs=>xs.all fun x =>
    guard pc x w && decide (instructionCycles i + φ x ≤ φ pc + debit ts pc.toNat)
def ok (φ : Pot) (ts : List Ticket) (pc : BitVec 64) (w : BitVec 32) : Bool :=
 match decodeInstruction w with
 | none=>false
 | some i=>instruction φ ts pc w i
def scan (φ : Pot) (ts : List Ticket) : Nat→ List (BitVec 32)→ Bool
 | _,[]=>true
 | addr,w :: ws=>ok φ ts (BitVec.ofNat 64 addr) w && scan φ ts (addr + 4) ws
end A156.DirectMeter
end
section
namespace A156.DirectMeter
def rows : List Ticket:=[
 ⟨5756,17,38⟩,
 ⟨7952,0,38⟩,
 ⟨9740,21,5⟩,
 ⟨10324,22,132⟩,
 ⟨10500,12,36⟩,
 ⟨10564,13,36⟩,
 ⟨10736,13,256⟩,
 ⟨10856,12,2145⟩,
 ⟨10892,31,44⟩,
 ⟨11008,12,2035⟩,
 ⟨11044,31,42⟩,
 ⟨11096,5,28⟩,
 ⟨11188,36,58⟩,
 ⟨11492,48,28⟩,
 ⟨12676,24,29⟩,
 ⟨13156,252,4⟩,
 ⟨13668,9,41⟩,
 ⟨13820,16,920⟩,
 ⟨13932,53,42⟩,
 ⟨14356,5,36⟩,
 ⟨14500,43,131⟩,
 ⟨14680,12,65⟩]
def potentialTable : Nat:=0x009100920093009400950096009700980099009a009b009c009d009e009f00a000a100a200a300a400a500a600a700a800a900aa00ab00ac00ad00ae00af00b000b100b200b300b4002300240023002400250026003600370036003700380039004000410040004100420043004400450046004700480049004a004b004c00420043004400450046004700480049004d00540058005400580059005a005b005c005d005e005f04880489048a048b048c048d048e048f0490049104920493049404950496049704980499049a049b049c049d049e049f04a004a104a204a304a404a504a604a704a804a904aa04ab04ac04ad04ae04af04b004b104b204b304b404b504b604b704b804b904ba04bb04bc04bd04be04bf04c004c104c204c304c404c504c604c704c804c904ca04cb04cc04cd04ce04cf04d004d104d204d304d404d504d604d704d804d904da04db04dc04dd04de04df04e004e104e204e304e404e504e604e704e804e904ea04eb04ec04ed04f104f204f304f404f504f604eb04ec04ed04ee04ef04f004f104f204f304f404f504f604f704f804f904dc04dd04de04df04e004e104e204e304e404e504e604e704e804e904ea04eb04ec04ed04ee04ef04f004f104f204f304f404f504f604f704f804f904cf04d004d104d204d304d404d504d604d704d804d904da04db04fa04fb04fc04fd04fe04ff0500050105020503050405050506050705080509050a050e050f051005140515051605120513051405150516051705180519051a051b051c051d051e051f0520052105220523052405250526052705280529052a052b052c052d052e052f0530053105320533053405350536053705380539053a053b053c053d053e053f0540054105420543054405450546054705480549054a054b054c054d054e054f055005510552055305570558055c0560056105650569056a056e056f0570057405780579057a057e0582058305840588058c058d058e0592059605970598059c05a005a105a205a305a405a505a905aa05ab05ac05ad05ae057a057b057c057d057e05820583058405880589058d058e058f059005910592059305970598059c059d059e059f05a005a405a505a905aa059b059c059d059e05a205a305a705a805a905aa05ab05ac05ad05ae05af05b005b105b205b305b405b505b605b705b805b905ba05bb05bc05bd05be05bf05c005c105c205c305c405c505c605be05bf05c005c105c205c305c405c505c605c705c805c905ca05cb05cc05cd05ce05cf05d005d105d205d305d405d505d605d705d80019001a001b001c001d001e001f0020002100220023002400250026002700280029002a002b002c002d002e002f001400150016001700180019001a001a001b001400150016001700140015001600170014001500160017001800300031003200330014003400350036003700380039003a003b003c003d003e003f0040004100420043004400450046004700480049004a004b004c0003000400050006000700080009000a000b000c000d000e000f001000110012001300140014001500160017001400180019001a000e000f0010001100120013001400150016001700140015001600180019001a001b001c001d001e001f0020002100220023002400250026002700280029002a002b002c002d002e002f0030003100320033003400350036003700380039003a003b003c003d003e003f004000410042004300440045001a001b001c001d001e001f002000210046004700480049004a001b001c001d001e001f0020002100220023002400250026002700280029002a002b002c002d002e002f0030003100320033003400350036003700380039003a003b003c003d003e003f0040004100420043004400450046004700480049004a0033003400350036003700380039003a003b003c0040004100420046004700480049004a000100020003000400050006000700080009000a000b000c000d000e000f0010001100120013001400150016001700180019001a001b001c004b004c004d004e004f0050005100520053005400550056005700580059005a005b005f006000610065006600670068001f0020002100220023002400250026002700280029002a002b002c002d002e002f0030003100320033003400350036003700380039003a003b003c003d003e003f0040004100420043004400410042004300450046004700480049004a004b004c004d004e004f00500051005200560057005b005c005d005e005f00600061006200630064006500660067001e001f002000210022002700280029002a002b002c002d002e002f003000310032003300340035003a003b003c003d003e003f004d004e004f0050005100520053005400550056005700580059005a005b005c005d005e005f0060006100620063006400650066006700680069006a006b006c006d006e006f0070007100720073007400750076007700780079007a007b007c007d007e007f0060006100620063006400650066006700680069006d006e006f007300740075002c002d002e002f0030003100320033003400350036003700380039003a003b003c003d003e003f0040004100420043004400450049004a004b004c004d004e005200530060006100620063006400650066006700680069006a006b006c006d006e006f0070007100720073007400780079007a007b007c007d007e007f0050005100520053005400550056005700580059005a005e005f008000810082006a006b006c006d006e006f0070007100720073007700780079007d007e007f0036003700380039003a003b003c003d003e003f0040004100420043004400450046004700480049004a004b006a006b006c006d006e006f00700071007200730074007500760077007b007c007d007e007f008000810082005f00600061006200630064006500690083008400850086008700880089008a008b008c008d008e008f009000b500b400b500b600b700b800b900ba00bb00bc00bd00be00bf00c000a200a300a400a500a600a700ac00ad00a800a600a700a800a900aa00ab00ac00ad00ae00af00b000b100b200b300b400b500b600b700b800bc00bd00be00bf00c000c100c200c300c400c500a700a800a900aa00ab00ac00b100b200ad00ab00ac00ad00ae00af00b000b100b200b300b400b500b600b700b800b900ba00bb00bc00bd00c100c200c300c400c500c600c700c800c900ca00cb00bf00c000c100c200c300c400c500c600c700c800c900ca00cb00cc00cd00ce00cf00d000d100d200d300d400d500d600d700d800d900da00db00dc00dd00de00df00e300e400e500e600e700e800e900ea00eb00eb00df00e000e100e200e300e400e500e300e400e500e600e700e800e900ea00eb00e000e100e200ec00ed00ee00ef00f000f100f200f300f400f500f600f700fb00ff0100010401080109010a010b010c010d010e010f01100111011201160117011801190110011101120113011401150116011701180119010401050106010701080109010a010b010c010d010e010f0110011a011b011c011d011e011f0120012101220123012401250126012701280129012a012b012c012d012e012f013001310135013600ed00ee00ef00f000f100f200f300f400f500f600f700f800f900fa00fb00fc00fd00fe00ff0100010101020103010401050106010701080109010a010b010c010d010e010f0110011101120113011401150116011701180119011a011b011c011d011e011f0120012101220123012401250126012701280129012a012b012c0130013101320133013401350136013701380139013a013b013c013d013e013f0140014101420143014401450146014701480149014a014b014c014d014e014f0150015101520153015401550156015701580159015a0146014701480149014a014b014c014d014e014f015001510152015601570158015c015d015e015f0160016101180119011a011b011c011d011e011f0120012101220123012401250126012701280129012a012b012c012d012e012f01300131015b015c015d015e015f016001610162016301640165016601670129012a012b012d012e012f0130013101320133013401350136013701380139013a013b013c013d013e013f0140014101420143014401450146014701480149014a014b014c014d014e014f0150015101520153015401550156015701580159015a015b015c015d015e01680169016a016b016c016d016e016f0173017401750176017a017b017c017d017e017f0180013701380139013a013b013c013d013e013f0140014101420143014401450146014701480149014a014b014c014d014e014f01500151015201530156015701580159015a015b015c01600161016201660167016801690120012101220123012401250126012701280129012a012b012c012d012e012f013001310132013301340135013601370138015401550156015701580159015a015b015c015701580159015a015d015e015f016001610162016301640165016601670168016c016d016e017201730174012b012c012d012e012f0130013101320133013401350136013701380139013a013b013c013d013e013f015f0160016101620163016401650166016701680169016a016b016f017001710172017301740175017601770178017c017d017e018201830184013b013c013d013e013f0140014101420143014401450146014701480149014a014b014c014d014e014f0150015101520153015401550156015701580159015a015b015c015d015e015f0160016101620163016401650166014b014c014d014e014f0150015101520153015401550156015701580159015a015b015c016001610162016601670168011f0120012101220123012401250126012701280129012a012b012c012d012e012f01300131013201330134013501360153015401550156015701580159015a015b015c015d015e015f0160016401650166016701680169016a016b016c016d016e01720173017401780179017a013101320133013401350136013701380139013a013b013c013d013e013f014001410142014301440145014601470148014c014d014e014f0150015101520153015401550156015701580159015a015b015c015d016701680169016a016b016c016d0171017201730177017801790130013101320133013401350136013701380139013a013b013c013d013e013f0140014101420143014401450146014701480149014a014b014c014d015e015f0160016101620163016401650166016701680169016a016b016c016d016e016f0170017101720173017401750176017701780179017a017b017c017d017e017f0180018101820183018401850186018701880189018a018b018c018d018e018f0190019101920193019401950196019701980199019a019b019c019d019e019f01a001a101a201a301a401a501a601a701a801a901aa01ab01ac01ad01ae01af01b001b101b201b301b401b501b601b701b801b901ba01bb01bc01680169016a016b016c016d016e016f0170017101720173017401750176017701780179017a017b017c017d0181018201830187018801890140014101420143014401450146014701480149014a014b014c014d014e014f01500151015201530154015501560173017401750176017701780179017a017b017c017d017e017f0180018101820183018401850186018701880189018a018b018c018d018e018f0190019101920193019401950196019701980199019a019b019c019d019e019f01a001a101a201a301a701a801a901aa01ab01ac01ad01ae01af01b001b101b201b301b401b501b601b701bb01bc01c001c101c201c301c701c801c901ca01cb01cc01cd01ce01cf01d001d101d201d301d401d501d601d701db01dc01e001e101e201e301e401e501e601e701e801e901ea01eb01ec01f001f101f501f601f701f801fc01fd01fe01ff02030204020502060207020b020c020d020e02120213021402150216021702180219021a021b021c021d021e021f0223022402250226022702280229022a022b022c022d022e022f0230023102320233023402380239023d024102420243024402450246024702480249024a024b024c024d024e024f02500251025202560257025b025f0260026102620263026402650266026702680269026a026b026c026d026e027202730277027b027c027d027e027f0280028102820283028402850286028702880289028a028e028f0293029402950296029702980299029a029b029c029d029e029f02a002a102a202a302a702a802ac02ad02ae02af02b002b102b202b302b402b502b602b702b802b902bd02be02bf02c002c102c202c302c402c502c602c702c802c902ca02cb02cc02cd02ce02cf02d002d102d202d602d702db02dc02e002e102e202e302e402e502e602e702e802e902ea02eb02ec02ed02ee02ef02f002f102f202f302f402f802f902fa02fb02fc02fd02fe02ff0300030103020303030403050306030703080309030a030b030c030d03050306030703080309030a030b030f031003110312031303140315031603170318031c031d031e03220323032403280329032a032e032f0330033403350339033a033b033f03400341034203430344034503460336033703380339033a033b033c033d033e033f0340034103420343034403450346034703480349034a034b034c034d034e034f0350035103520356035703580359035d035e035f0360036103620363036403650366036703680369036a036b036c036d036e036f0370037103720373037403750376037703780379037a037b037c037d037e037f0380038103820383038403850386038703880389038a038b038c038d038e038f0390039103920396039703980399039a039b039c039d039e039f03a003a103a203a303a403a503a603a703a803a903aa03ab03ac03ad03ae03af03b003b103b503b603b703bb03bc03bd03be03bf03c003c103c203c303ab03ac03ad03ae03c403c503c603c703cb03cc03cd03ce03cf03d003d403d503d603d703d803ab03c003c103c203c303c403c803c903ca03cb03cc03cd03d903da03db03dc03dd03de03df03e003e103e503e603e703e803e903e003e103e503e603e703e803ea03eb03ec03ed03ee03ef03f003f103f503f603fa03fb03fc03fd03fe03ff04000401040504060407040b040c040d040e040f0410041104120413041404150416041704180419041a041b041c041d041e042204230427042b042c0430043104320436043704380439043a043b043c043d043e043f0443044404450449044a044b044c044d044e04520453045404550456045704580459045a045b045c045d045e045f0460046104620463046404650466041d041e041f0420042104220423042404250426042704280429042a042b042c042d042e042f0430043104320433043404350436043704380439043a043b043c043d043e043f0440044104420443044404450446044704480449044a044b044c044d044e044f0450045104520453045404550456045704580459045a045b045c045d045e045f0460046104620463046404650466046704680469046a046b046c046d046e046f0470047104720473047404750476047704780479047a047b047c047d047e047f048004810482048304840003000400050006000700080009000a000b000c000d000e000f001000110012001304850486048705d905da05db05dc05dd05de05df05e005e105e205e305e405e505e605e705e805e905ea05eb05ec05ed0001000205ee05ef
def credit (pc : BitVec 64) : Nat :=
 (potentialTable >>> (16*((pc.toNat - 4096)/4))) % 65536
theorem initial : credit 4096=1519:=by decide +kernel
theorem sum_caps : ceiling rows=89893:=by decide +kernel
end A156.DirectMeter
end
section
namespace A156.DirectMeter
open A156.Images
theorem direct_scan : scan credit rows 4096 verifyImage.code=true:=by decide +kernel
end A156.DirectMeter
end
section
namespace A156.DirectMeter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Control
variable {φ : Pot} {ts : List Ticket} {s t : MachineState} {im : Image} {i : Instruction}
theorem scan_at {ws : List (BitVec 32)} {a n : Nat} {w : BitVec 32}
    (h : scan φ ts a ws=true) (he : ws[n]? = some w) :
    ok φ ts (BitVec.ofNat 64 (a+4*n)) w=true:=by
  induction ws generalizing a n with
  | nil=>simp at he
  | cons u us ih =>
    simp only [scan,Bool.and_eq_true] at h
    cases n with
    | zero =>
      simp at he
      subst u
      simpa using h.1
    | succ n =>
      have h' := ih h.2 (show us[n]? = some w from he)
      rwa [show a + 4 * (n+1)=a+4+4*n by omega]
def Ready (s : MachineState) : Prop :=
 s.pc=4108→ s.getReg .x5=1
def Good (φ : Pot) (ts : List Ticket) (s : MachineState) (i : Instruction) : Prop :=
 ∃ w,decodeInstruction w=some i∧instruction φ ts s.pc w i=true
theorem fetched (hc : scan φ ts 4096 im.code=true) (hf : fetch im s=some i) :
   Good φ ts s i:=by
 unfold fetch at hf
 split at hf
 · next ha =>
     cases he : im.code[(s.pc.toNat - 0x1000)/4]? with
     | none=>rw [he] at hf; contradiction
     | some w =>
       rw [he] at hf
       change decodeInstruction w=some i at hf
       have ho:=scan_at hc he
       rw [show 4096+4*((s.pc.toNat - 0x1000)/4) = s.pc.toNat by omega,
         BitVec.ofNat_toNat] at ho
       exact ⟨w,hf,by simpa [ok,hf] using ho⟩
 · contradiction
theorem minimum (h : Good φ ts s i) : 1 ≤ φ s.pc:=by
 obtain ⟨_,_,hw⟩:=h
 exact of_decide_eq_true (Bool.and_eq_true_iff.mp hw).1
theorem hash_credit (h : Good φ ts s (.base .ECALL)) (hr : Ready s)
  (hz : s.getReg .x5=0) (a : BitVec 256) :
  Ready (writeHash s a) ∧ φ (writeHash s a).pc ≤ φ s.pc + debit ts s.pc.toNat + 73:=by
 obtain ⟨_,_,hw⟩:=h
 have hn : s.pc ≠ 4108:=by
  intro he
  have hh:=hr he
  rw [hz] at hh
  contradiction
 simp only [instruction,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
  bne_iff_ne,decide_eq_true_eq,hn,false_or] at hw
 exact ⟨fun he=>False.elim (hw.2.1 he),hw.2.2⟩
theorem set_guard (ho : ordinaryStep s (.base (.ADDI .x5 .x0 1))=some t) :
  t.getReg .x5=1:=by
 change some (execInstrBr s (.ADDI .x5 .x0 1))=some t at ho
 have he:=Option.some.inj ho
 subst t
 rfl
theorem normal_credit (h : Good φ ts s i) (ho : ordinaryStep s i=some t) :
   Ready t∧instructionCycles i + φ t.pc ≤ φ s.pc + debit ts s.pc.toNat:=by
 obtain ⟨w,hi,hw⟩:=h
 unfold instruction at hw
 have hb:=(Bool.and_eq_true_iff.mp hw).2
 split at hb
 · contradiction
 split at hb
 · contradiction
 next xs eq =>
   have hx:=List.all_eq_true.mp hb t.pc (succs_sound ho eq)
   simp only [guard,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
     bne_iff_ne,decide_eq_true_eq] at hx
   refine ⟨fun he => ?_,hx.2⟩
   have hw' := (hx.1.resolve_left (fun hne => hne he)).2
   subst w
   change some (.base (.ADDI .x5 .x0 1))=some i at hi
   cases Option.some.inj hi
   exact set_guard ho
end A156.DirectMeter
end
section
namespace A156.DirectMeter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
def seen (h : Hash) (im : Image) : Nat→ MachineState→ List Nat
 | 0,_=>[]
 | fuel+1,s =>
   match fetch im s with
   | none=>[]
   | some (.base .ECALL) =>
       s.pc.toNat :: (if s.getReg .x5=0 && hashArgumentsValid s then
         seen h im fuel (writeHash s (h (hashInput s)))
       else [])
   | some i => s.pc.toNat :: (match ordinaryStep s i with
       | none=>[]
       | some t=>seen h im fuel t)
variable {φ : Pot} {ts : List Ticket} {im : Image}
theorem meter (hc : scan φ ts 4096 im.code=true) (h : Hash) (fuel : Nat)
   (s : MachineState) (hr : Ready s) :
   let r:=evalWithAnswerFn h (execute im fuel s)
   r.cycles ≤ φ s.pc + ((seen h im fuel s).map (debit ts)).sum + 203*r.compressions:=by
 dsimp only
 induction fuel generalizing s with
 | zero=>simp only [execute,evalWithAnswerFn_pure,Nat.zero_le]
 | succ n ih =>
   rw [execute,seen]
   cases hf : fetch im s with
   | none=>simp only [evalWithAnswerFn_pure,Nat.zero_le]
   | some i =>
     have hg:=fetched hc hf
     have pos:=minimum hg
     rcases Classical.em (i = .base .ECALL) with he | he
     · subst i
       by_cases hv : (s.getReg .x5=0 && hashArgumentsValid s)=true
       · have hz:=of_decide_eq_true (Bool.and_eq_true_iff.mp hv).1
         have step:=hash_credit hg hr hz (h (hashInput s))
         have tail:=ih _ step.1
         have query : evalWithAnswerFn h (HashSpec.query (hashInput s))=h (hashInput s):=rfl
         simp only [hv,if_true,evalWithAnswerFn_bind,query,evalWithAnswerFn_pure,
           Execution.charge,ORACLE_QUERY_RISCV_CYCLES,List.map_cons,List.sum_cons]
         have positive : 1 ≤ (hashInput s).blocks:=Nat.succ_pos _
         omega
       · simp only [if_neg hv]
         by_cases hfive : s.getReg .x5=1 <;>
           simp only [hfive,if_true,if_false,evalWithAnswerFn_pure] <;> omega
     · split
       · contradiction
       · next e=>exact (he (Option.some.inj e)).elim
       next _ eq =>
         cases eq
         cases ho : ordinaryStep s i with
         | none=>simp only [evalWithAnswerFn_pure]; omega
         | some t =>
           have step:=normal_credit hg ho
           have tail:=ih _ step.1
           simp only [evalWithAnswerFn_bind,evalWithAnswerFn_pure,Execution.charge]
           simp only [ho,List.map_cons,List.sum_cons]
           omega
end A156.DirectMeter
end
section
namespace A156.DirectMeter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open A156.Images
theorem prefix_price (im : Image) (code : im.code=verifyImage.code)
  (h : Hash) (n : Nat) (s : MachineState) (entry : s.pc=4096)
  (caps : Bounded rows (seen h im n s)) :
  let r:=evalWithAnswerFn h (execute im n s)
  r.cycles ≤ 91412 + 203*r.compressions:=by
 have scan' : scan credit rows 4096 im.code = true := code.symm ▸ direct_scan
 have ready : Ready s:=by intro h; rw [entry] at h; contradiction
 have me := meter scan' h n s ready
 have fee:=charge_le rows _ caps
 rw [sum_caps] at fee
 rw [entry,initial] at me
 dsimp only
 omega
theorem entry_pc (sub : Submission) (x : Input sub.sizes .verify) :
  (initialState sub .verify x).pc=4096:=by
 obtain ⟨m,pk,sig⟩:=x
 simp only [initialState,inputBuffers,List.foldl_cons,List.foldl_nil,MachineState.pc_setReg,
  MachineState.pc_writeBytesAsWords]
 rfl
def visits (sub : Submission) (h : Hash) (x : Input sub.sizes .verify) :=
 seen h (sub.image .verify) CYCLE_LIMIT (initialState sub .verify x)
theorem run_price (sub : Submission) (code : (sub.image .verify).code=verifyImage.code)
  (h : Hash) (x : Input sub.sizes .verify) (caps : Bounded rows (visits sub h x)) :
  let r:=evalWithAnswerFn h (sub.run .verify x)
  r.cycles ≤ 91412 + 203*r.compressions:=by
 simp only [Submission.run,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
 exact prefix_price _ code _ _ _ (entry_pc sub x) caps
theorem machine_price (sub : Submission) (code : (sub.image .verify).code=verifyImage.code)
  (h : Hash) (x : Input sub.sizes .verify) (caps : Bounded rows (visits sub h x))
  (blocks : (evalWithAnswerFn h (sub.run .verify x)).compressions ≤ 2244) :
  (evalWithAnswerFn h (sub.run .verify x)).cycles ≤ 547200:=by
 have p:=run_price sub code h x caps
 omega
theorem verification (sub : Submission)
  (code : (sub.image .verify).code=verifyImage.code)
  (caps : ∀ h x,Bounded rows (visits sub h x))
  (blocks : ∀ h x,(evalWithAnswerFn h (sub.run .verify x)).compressions ≤ 2244) :
  sub.VerificationCycles 547200:=fun h x=>machine_price sub code h x (caps h x) (blocks h x)
end A156.DirectMeter
end
section
namespace A156.Clock
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Control
private def srcEq (x y : Src) : Bool :=
 match x,y with
 | .reg a,.reg b=>decide (a=b)
 | .imm a,.imm b=>decide (a=b)
 | .pc,.pc=>true
 | _,_=>false
private theorem src_eq {x y : Src} (h : srcEq x y=true) : x=y:=by
  cases x <;> cases y <;> simp_all [srcEq]
inductive Rule (T : Type)
| pass (live : List Reg) (targets : List T)
| alu (rd : Reg) (op : BinOp) (x y : Src) (dst : T)
| branch (op : CmpOp) (a b : Reg) (yes no : T)
variable {T : Type} [DecidableEq T]
def update (m : Micro) : Option Reg :=
 match m with
 | .alu rd .. | .load _ rd .. | .jal rd .. | .jalr rd .. => some rd
 | _=>none
def Rule.valid (mark : Word→ T) (pc : Word) (i : Instruction) (m : Micro) :
   Rule T→ Bool
 | .pass live dest =>
    (match update m with | none=>true | some rd=>decide (rd ∉ live)) &&
    (match succs pc i with | some xs=>xs.all (fun x=>decide (mark x ∈ dest)) | _=>false)
 | .alu rd op x y j =>
    match m with
    | .alu rd' op' a b => decide (rd' = rd ∧ rd ≠ .x0 ∧ op' = op ∧ mark (pc+4) = j)
       && srcEq a x && srcEq b y
    | _=>false
 | .branch op a b yes no =>
    match m with
    | .branch op' a' b' off =>
      decide (op' = op ∧ a' = a ∧ b' = b ∧ mark (pc+off) = yes ∧ mark (pc+4) = no)
    | _=>false
def Rule.holds (s t : MachineState) (next : T) : Rule T→ Prop
 | .pass live dest=>next ∈ dest ∧ ∀ r ∈ live,t.getReg r=s.getReg r
 | .alu rd op x y j=>next=j ∧
   ∀ r,t.getReg r=if rd=r then op.eval (x.eval s) (y.eval s) else s.getReg r
 | .branch op a b yes no =>
   next=(if op.eval (s.getReg a) (s.getReg b) then yes else no) ∧
   ∀ r,t.getReg r=s.getReg r
theorem preserved (m : Micro) {s t : MachineState} (ho : m.exec s=some t)
    (r : Reg) (h : update m ≠ some r) : t.getReg r=s.getReg r:=by
  cases m <;> simp only [Micro.exec] at ho <;> simp only [update,ne_eq,Option.some.injEq] at h
  · cases Option.some.inj ho
    exact MachineState.getReg_setReg_ne _ _ _ _ h
  · split at ho
    · cases Option.some.inj ho
      exact MachineState.getReg_setReg_ne _ _ _ _ h
    contradiction
  · next k _ _ _ =>
      split at ho
      · cases Option.some.inj ho
        cases k <;> rfl
      contradiction
  · cases Option.some.inj ho; rfl
  · cases Option.some.inj ho
    exact MachineState.getReg_setReg_ne _ _ _ _ h
  · cases Option.some.inj ho
    exact MachineState.getReg_setReg_ne _ _ _ _ h
theorem Rule.sound {s t : MachineState} {i : Instruction} {m : Micro}
    {mark : Word→ T} {rule : Rule T}
    (ho : ordinaryStep s i=some t) (hc : classify i=some m)
    (hv : rule.valid mark s.pc i m=true) : rule.holds s t (mark t.pc):=by
  have hm:=ho
  rw [classify_sound hc] at hm
  cases rule with
  | pass live dest =>
    simp only [Rule.valid,Bool.and_eq_true] at hv
    obtain ⟨keep,targets⟩:=hv
    constructor
    · split at targets
      next xs hs=>exact of_decide_eq_true (List.all_eq_true.mp targets t.pc (succs_sound ho hs))
      contradiction
    intro r hr
    apply preserved m hm r
    intro he
    rw [he] at keep
    exact (of_decide_eq_true keep) hr
  | alu rd op x y j =>
    cases m <;> simp only [Rule.valid,Bool.and_eq_true,decide_eq_true_eq] at hv <;> try contradiction
    obtain ⟨⟨⟨rfl,hn,rfl,hj⟩,hx⟩,hy⟩:=hv
    cases src_eq hx
    cases src_eq hy
    cases Option.some.inj hm
    refine ⟨hj,fun r => ?_⟩
    rw [MachineState.getReg_setPC]
    split
    · next he=>subst r; exact MachineState.getReg_setReg_eq hn
    next he=>exact MachineState.getReg_setReg_ne _ _ _ _ he
  | branch op a b yes no =>
    cases m <;> simp only [Rule.valid,decide_eq_true_eq] at hv <;> try contradiction
    obtain ⟨rfl,rfl,rfl,hy,hn⟩:=hv
    simp only [Micro.exec] at hm
    cases Option.some.inj hm
    refine ⟨?_,fun _=>rfl⟩
    rw [show ∀ (u : MachineState) (p : Word),(u.setPC p).pc=p from fun _ _=>rfl]
    split
    · exact hy
    exact hn
end A156.Clock
end
section
namespace A156.Clock
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.DirectMeter A156.Images
structure Plan (T : Type) where
 mark : Word→ T
 rule : T→ Rule T
variable {T : Type} [DecidableEq T] (p : Plan T)
def Plan.check (pc : Word) (i : Instruction) : Bool :=
 let r:=p.rule (p.mark pc)
 match i with
 | .base .ECALL =>
   match r with
   | .pass [] dest=>pc == 4108 || decide (p.mark (pc+4) ∈ dest)
   | _=>false
 | _ => match classify i with
   | none=>false
   | some m=>r.valid p.mark pc i m
def Plan.scan : Nat→ List (BitVec 32)→ Bool
 | _,[]=>true
 | a,w :: ws =>
   (match decodeInstruction w with
     | none=>false
     | some i=>p.check (BitVec.ofNat 64 a) i) && Plan.scan (a+4) ws
theorem Plan.at_index {ws : List (BitVec 32)} {a n : Nat} {w : BitVec 32} {i : Instruction}
    (h : p.scan a ws=true) (he : ws[n]? = some w) (hw : decodeInstruction w=some i) :
    p.check (BitVec.ofNat 64 (a+4*n)) i=true:=by
  induction ws generalizing a n with
  | nil=>simp at he
  | cons u us ih =>
    simp only [Plan.scan,Bool.and_eq_true] at h
    cases n with
    | zero =>
      simp at he
      subst u
      simpa [hw] using h.1
    | succ n =>
      have h' := ih h.2 (show us[n]? = some w from he)
      rwa [show a + 4 * (n+1)=a+4+4*n by omega]
theorem Plan.fetched {im : Image} {s : MachineState} {i : Instruction}
    (hc : p.scan 4096 im.code=true) (hf : fetch im s=some i) :
    p.check s.pc i=true:=by
  unfold fetch at hf
  split at hf
  · next ha =>
      cases he : im.code[(s.pc.toNat - 0x1000)/4]? with
      | none=>rw [he] at hf; contradiction
      | some w =>
        rw [he] at hf
        change decodeInstruction w=some i at hf
        have ho:=p.at_index hc he hf
        rw [show 4096+4*((s.pc.toNat - 0x1000)/4) = s.pc.toNat by omega,
          BitVec.ofNat_toNat] at ho
        simpa using ho
  · contradiction
theorem Plan.ordinary {s t : MachineState} {i : Instruction}
    (hc : p.check s.pc i=true) (ho : ordinaryStep s i=some t) :
    (p.rule (p.mark s.pc)).holds s t (p.mark t.pc):=by
  simp only [Plan.check] at hc
  split at hc
  · contradiction
  split at hc
  · contradiction
  next m he=>exact Rule.sound ho he hc
theorem Plan.hashed {s : MachineState}
    (hc : p.check s.pc (.base .ECALL)=true) (hr : Ready s)
    (hz : s.getReg .x5=0) (a : BitVec 256) :
    (p.rule (p.mark s.pc)).holds s (writeHash s a) (p.mark (writeHash s a).pc):=by
  simp only [Plan.check] at hc
  split at hc
  next dest he =>
    rw [he]
    simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
    rcases hc with hc | hc
    · have heq:=hr hc
      rw [hz] at heq
      contradiction
    exact ⟨hc,fun _ he=>False.elim (List.not_mem_nil he)⟩
  contradiction
def hit (site q : T):=if q=site then 1 else 0
structure Rank (site : T) where
 inv : T→ MachineState→ Nat→ Prop
 paid : ∀ {q s k},inv q s k→ hit site q ≤ k
 next : ∀ {q s k r t},inv q s k→ (p.rule q).holds s t r→
   ∃ k', inv r t k' ∧ hit site q + k' ≤ k
theorem Plan.bound {im : Image} (code : im.code=verifyImage.code)
    (valid : p.scan 4096 verifyImage.code=true) (target : Nat)
    {site : T} (mark : p.mark (BitVec.ofNat 64 target)=site)
    (rank : Rank p site) (h : Hash) (fuel : Nat) (s : MachineState) (hr : Ready s)
    (k : Nat) (hi : rank.inv (p.mark s.pc) s k) :
    (seen h im fuel s).count target ≤ k:=by
  have hs : A156.DirectMeter.scan credit rows 4096 im.code=true:=code.symm ▸ direct_scan
  have hc : p.scan 4096 im.code=true:=code.symm ▸ valid
  induction fuel generalizing s k with
  | zero=>simp [seen]
  | succ n ih =>
    have fee : (if s.pc.toNat == target then 1 else 0) ≤ hit site (p.mark s.pc):=by
      split
      next he =>
        have hs' : s.pc = BitVec.ofNat 64 target := by rw [← beq_iff_eq.mp he]; simp
        simp [hs',mark,hit]
      exact Nat.zero_le _
    have paid:=le_trans fee (rank.paid hi)
    rw [seen]
    cases hf : fetch im s with
    | none=>simp
    | some i =>
      have ha:=p.fetched hc hf
      have hg:=A156.DirectMeter.fetched hs hf
      rcases Classical.em (i = .base .ECALL) with he | he
      · subst i
        by_cases hv : (s.getReg .x5=0 && hashArgumentsValid s)=true
        · have hz:=of_decide_eq_true (Bool.and_eq_true_iff.mp hv).1
          have step:=hash_credit hg hr hz (h (hashInput s))
          obtain ⟨k',hi',drop⟩:=rank.next hi (p.hashed ha hr hz (h (hashInput s)))
          have tail := ih _ step.1 k' hi'
          simp only [hv,if_true,List.count_cons]
          omega
        · simp only [if_neg hv,List.count_cons,List.count_nil,zero_add]; exact paid
      · split
        · contradiction
        · next e=>exact (he (Option.some.inj e)).elim
        next _ eq =>
          cases eq
          cases ho : ordinaryStep s i with
          | none=>simp only [List.count_cons,List.count_nil,zero_add]; exact paid
          | some t =>
            have step:=normal_credit hg ho
            obtain ⟨k',hi',drop⟩:=rank.next hi (p.ordinary ha ho)
            have tail := ih _ step.1 k' hi'
            simp only [List.count_cons]
            omega
end A156.Clock
end
section
namespace A156.Clock.Ratio
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.DirectMeter A156.Images
variable {T : Type} [DecidableEq T] (p : A156.Clock.Plan T)
def Scale.check (pc : Word) (i : Instruction) : Bool :=
 let r:=p.rule (p.mark pc)
 match i with
 | .base .ECALL =>
   match r with
   | .pass _ dest=>pc == 4108 || decide (p.mark (pc+4) ∈ dest)
   | _=>false
 | _ => match classify i with
   | none=>false
   | some m=>r.valid p.mark pc i m
def Scale.scan : Nat→ List (BitVec 32)→ Bool
 | _,[]=>true
 | a,w :: ws =>
   (match decodeInstruction w with
     | none=>false
     | some i=>Scale.check p (BitVec.ofNat 64 a) i) && Scale.scan (a+4) ws
theorem Scale.at_index {ws : List (BitVec 32)} {a n : Nat} {w : BitVec 32} {i : Instruction}
    (h : Scale.scan p a ws=true) (he : ws[n]? = some w) (hw : decodeInstruction w=some i) :
    Scale.check p (BitVec.ofNat 64 (a+4*n)) i=true:=by
  induction ws generalizing a n with
  | nil=>simp at he
  | cons u us ih =>
    simp only [Scale.scan,Bool.and_eq_true] at h
    cases n with
    | zero =>
      simp at he
      subst u
      simpa [hw] using h.1
    | succ n =>
      have h' := ih h.2 (show us[n]? = some w from he)
      rwa [show a + 4 * (n+1)=a+4+4*n by omega]
theorem Scale.fetched {im : Image} {s : MachineState} {i : Instruction}
    (hc : Scale.scan p 4096 im.code=true) (hf : fetch im s=some i) :
    Scale.check p s.pc i=true:=by
  unfold fetch at hf
  split at hf
  · next ha =>
      cases he : im.code[(s.pc.toNat - 0x1000)/4]? with
      | none=>rw [he] at hf; contradiction
      | some w =>
        rw [he] at hf
        change decodeInstruction w=some i at hf
        have ho:=Scale.at_index p hc he hf
        rw [show 4096+4*((s.pc.toNat - 0x1000)/4) = s.pc.toNat by omega,
          BitVec.ofNat_toNat] at ho
        simpa using ho
  · contradiction
theorem Scale.ordinary {s t : MachineState} {i : Instruction}
    (hc : Scale.check p s.pc i=true) (ho : ordinaryStep s i=some t) :
    (p.rule (p.mark s.pc)).holds s t (p.mark t.pc):=by
  simp only [Scale.check] at hc
  split at hc
  · contradiction
  split at hc
  · contradiction
  next m he=>exact Rule.sound ho he hc
theorem Scale.hashed {s : MachineState}
    (hc : Scale.check p s.pc (.base .ECALL)=true) (hr : Ready s)
    (hz : s.getReg .x5=0) (a : BitVec 256) :
    (p.rule (p.mark s.pc)).holds s (writeHash s a) (p.mark (writeHash s a).pc):=by
  simp only [Scale.check] at hc
  split at hc
  next live dest he =>
    rw [he]
    simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
    rcases hc with hc | hc
    · have heq:=hr hc
      rw [hz] at heq
      contradiction
    exact ⟨hc,fun _ _=>rfl⟩
  contradiction
def grant (refill : T) (size : Nat) (q : T):=if q=refill then size else 0
structure Account (site refill : T) (size : Nat) where
 inv : T→ MachineState→ Nat→ Prop
 paid : ∀ {q s k},inv q s k→ hit site q ≤ k + grant refill size q
 next : ∀ {q s k r t},inv q s k→ (p.rule q).holds s t r→
   ∃ k', inv r t k' ∧ hit site q + k' ≤ k + grant refill size q
theorem Scale.bound {im : Image} (code : im.code=verifyImage.code)
    (valid : Scale.scan p 4096 verifyImage.code=true) (target : Nat)
    {site : T} (mark : p.mark (BitVec.ofNat 64 target)=site)
    (origin : Nat) {refill : T} (refillAt : ∀ pc,p.mark pc=refill→ pc.toNat=origin)
    {size : Nat} (rank : Account p site refill size) (h : Hash) (fuel : Nat) (s : MachineState) (hr : Ready s)
    (k : Nat) (hi : rank.inv (p.mark s.pc) s k) :
    (seen h im fuel s).count target ≤ k + size * (seen h im fuel s).count origin:=by
  have hs : A156.DirectMeter.scan credit rows 4096 im.code=true:=code.symm ▸ direct_scan
  have hc : Scale.scan p 4096 im.code=true:=code.symm ▸ valid
  induction fuel generalizing s k with
  | zero=>simp [seen]
  | succ n ih =>
    have fee : (if s.pc.toNat == target then 1 else 0) ≤ hit site (p.mark s.pc):=by
      split
      next he =>
        have hs' : s.pc = BitVec.ofNat 64 target := by rw [← beq_iff_eq.mp he]; simp
        simp [hs',mark,hit]
      exact Nat.zero_le _
    have give : grant refill size (p.mark s.pc) ≤ size * (if s.pc.toNat == origin then 1 else 0):=by
      unfold grant
      split
      next e=>simp [refillAt _ e]
      exact Nat.zero_le _
    have paid:=le_trans fee (rank.paid hi)
    rw [seen]
    cases hf : fetch im s with
    | none=>simp
    | some i =>
      have ha:=Scale.fetched p hc hf
      have hg:=A156.DirectMeter.fetched hs hf
      rcases Classical.em (i = .base .ECALL) with he | he
      · subst i
        by_cases hv : (s.getReg .x5=0 && hashArgumentsValid s)=true
        · have hz:=of_decide_eq_true (Bool.and_eq_true_iff.mp hv).1
          have step:=hash_credit hg hr hz (h (hashInput s))
          obtain ⟨k',hi',drop⟩:=rank.next hi (Scale.hashed p ha hr hz (h (hashInput s)))
          have tail := ih _ step.1 k' hi'
          simp only [hv,if_true,List.count_cons,Nat.mul_add]
          omega
        · simp only [if_neg hv,List.count_cons,List.count_nil,zero_add]; omega
      · split
        · contradiction
        · next e=>exact (he (Option.some.inj e)).elim
        next _ eq =>
          cases eq
          cases ho : ordinaryStep s i with
          | none=>simp only [List.count_cons,List.count_nil,zero_add]; omega
          | some t =>
            have step:=normal_credit hg ho
            obtain ⟨k',hi',drop⟩:=rank.next hi (Scale.ordinary p ha ho)
            have tail := ih _ step.1 k' hi'
            simp only [List.count_cons,Nat.mul_add]
            omega
end A156.Clock.Ratio
end
section
namespace A156.Clock.Local
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter
def follow (layer : Nat) (s : MachineState) : Nat :=
 if s.pc=0x3364 then (s.getReg .x28).toNat else layer
inductive Reach (h : Hash) (im : Image) (start : MachineState) : MachineState→ Nat→ Prop
| init : Reach h im start start 0
| ordinary {s t : MachineState} {i : Instruction} {layer : Nat}
    (prev : Reach h im start s layer) (read : fetch im s=some i)
    (ok : ordinaryStep s i=some t) : Reach h im start t (follow layer s)
| hash {s : MachineState} {layer : Nat} (prev : Reach h im start s layer)
    (read : fetch im s=some (.base .ECALL)) (zero : s.getReg .x5=0)
    (valid : hashArgumentsValid s=true) :
    Reach h im start (writeHash s (h (hashInput s))) (follow layer s)
def width (l : Nat):=if l=0∨l=2 then 55 else if l=1 then 44 else 44
def digits (l : Nat):=if l=0∨l=2 then 21 else 22
def height (l : Nat):=if l=1 then 10 else 9
def basic (l : Nat):=digits l - 7
def right (l : Nat):=digits l / 2
def word (n : Nat):=BitVec.ofNat 64 n
structure LocalReads (s : MachineState) (layer : Nat) : Prop where
 owner : s.pc=0x260c→ (s.getReg .x15).toNat ≤ 5
 reload : s.pc=0x3278∨s.pc=0x32f0→ s.getReg .x28=word (layer+1)
 split : s.pc=0x28f8→ s.getReg .x17=0∧s.getReg .x31=1 ∧
  2 ≤ (s.getReg .x15).toNat∧(s.getReg .x15).toNat ≤ 512
 first : s.pc=0x2a0c→ s.getReg .x18=11∧s.getReg .x28=word (width layer)
 second : s.pc=0x2aa4→ s.getReg .x17=word (right layer) ∧
  s.getReg .x1=word (width layer)
 fold : s.pc=0x2b44→ s.getReg .x24=word (digits layer) ∧
  s.getReg .x6=word (basic layer)
 tree : s.pc=0x30cc→ 1 ≤ (s.getReg .x9).toNat ∧
  (s.getReg .x9).toNat ≤ height layer - 2
def Disciplined (h : Hash) (im : Image) (start : MachineState) :=
 ∀ s layer,Reach h im start s layer→ LocalReads s layer
end A156.Clock.Local
end
section
namespace A156.Clock.Local.Data
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon
theorem getMem_writeBytesAsWords_ne (s : MachineState) (base : Word) (bs : List (BitVec 8)) (a : Word)
   (h : ∀ k,8 * k < bs.length→ a ≠ base + BitVec.ofNat 64 (8 * k)) :
   (s.writeBytesAsWords base bs).getMem a=s.getMem a:=by
 induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
 | h bs ih =>
   cases bs with
   | nil=>unfold MachineState.writeBytesAsWords; rfl
   | cons b bs' =>
     rw [MachineState.writeBytesAsWords]
     have hlen : ((b :: bs').drop 8).length < (b :: bs').length:=by simp
     rw [ih _ hlen]
     · exact MachineState.getMem_setMem_ne (by simpa using h 0 (by simp))
     · intro k hk; simp only [List.length_drop,List.length_cons] at hk
       have hne:=h (k + 1) (by simp; omega)
       intro heq; apply hne; rw [heq,BitVec.add_assoc]; congr 1
       apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
       have h8 : (8 : Word).toNat=8:=rfl; rw [h8]; omega
theorem word_read (s : MachineState) (base : Word) (bs : List Byte) (k : Nat)
   (safe : base.toNat + bs.length + 8 < 2 ^ 64) (inside : 8*k < bs.length) :
   (s.writeBytesAsWords base bs).getMem (base + word (8*k)) =
     bytesToWordLE ((bs.drop (8*k)).take 8):=by
 induction k generalizing s base bs with
 | zero =>
   cases bs with
   | nil=>simp at inside
   | cons b bs =>
     rw [MachineState.writeBytesAsWords]
     change ((s.setMem base _).writeBytesAsWords (base+8) _).getMem (base + 0)=_
     rw [add_zero,getMem_writeBytesAsWords_ne]
     · exact MachineState.getMem_setMem_eq
     intro j hj eq
     simp only [List.length_drop,List.length_cons] at hj safe
     have w:=congrArg BitVec.toNat eq
     rw [BitVec.add_assoc,BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_ofNat,
         show (8 : Word).toNat=8 from rfl,
         Nat.mod_eq_of_lt (show 8*j < 2^64 by omega),
         Nat.mod_eq_of_lt (show 8 + 8*j < 2^64 by omega),
         Nat.mod_eq_of_lt (by omega)] at w
     omega
 | succ k ih =>
   cases bs with
   | nil=>simp at inside
   | cons b bs =>
     simp only [List.length_cons] at safe inside
     have eq : base + word (8*(k+1))=base + 8 + word (8*k):=by
       rw [BitVec.add_assoc]
       change base + word _=base + (word 8 + word _)
       unfold word
       rw [BitVec.ofNat_add_ofNat,show 8*(k+1)=8+8*k by omega]
     rw [MachineState.writeBytesAsWords,eq,ih,List.drop_drop,show 8*(k+1)=8+8*k by omega]
     · rw [BitVec.toNat_add,show (8 : Word).toNat = 8 from rfl,Nat.mod_eq_of_lt (by omega)]
       simp only [List.length_drop,List.length_cons]
       omega
     · simp only [List.length_drop,List.length_cons]
       omega
theorem below (s : MachineState) (base : Word) (bs : List Byte) (a : Word)
   (bound : base.toNat + bs.length ≤ a.toNat) :
   (s.writeBytesAsWords base bs).getMem a=s.getMem a:=by
 apply getMem_writeBytesAsWords_ne
 intro k hk he
 have ha:=a.isLt
 have eq:=congrArg BitVec.toNat he
 rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 8*k < 2^64 by omega),
   Nat.mod_eq_of_lt (by omega)] at eq
 omega
end A156.Clock.Local.Data
end
section
namespace A156.Clock.Local.Data
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon
def inputs (im : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2736) :=
 (((initialMachine.writeBytesAsWords (word (dataBase im)) im.data).writeBytesAsWords
  (word 48) (bytes m)).writeBytesAsWords (word 32) (bytes pk)).writeBytesAsWords (word 80) (bytes sig)
theorem initial_eq (key sign im : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2736) :
  initialState (submitted (impl key sign im)) .verify (m,pk,sig) =
  (inputs im m pk sig).setReg .x2 (word (dataBase im)):=rfl
theorem loaded_sp (key sign im : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2736) :
  (initialState (submitted (impl key sign im)) .verify (m,pk,sig)).getReg .x2 =
  word (dataBase im):=by
 rw [initial_eq,MachineState.getReg_setReg_eq (by decide : Reg.x2 ≠ .x0)]
theorem length_bytes {n : Nat} (v : Bytes n) : (bytes v).length=n:=by
  simp [bytes]
theorem load_point (key sign im : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2736)
  (k : Nat) (h : 8*k < im.data.length) (above : 2828 ≤ dataBase im)
  (small : dataBase im + im.data.length + 8 < 2^64) :
  (initialState (submitted (impl key sign im)) .verify (m,pk,sig)).getMem
   (word (dataBase im + 8*k))=bytesToWordLE ((im.data.drop (8*k)).take 8):=by
 have ha : 2828 ≤ (word (dataBase im + 8*k)).toNat:=by
  rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega
 have hi (n : Nat) (bs : List Byte) (ok : n+bs.length ≤ 2828) (s : MachineState) :
   (s.writeBytesAsWords (word n) bs).getMem (word (dataBase im + 8*k)) =
   s.getMem (word (dataBase im + 8*k)):=by
  apply below
  apply Nat.le_trans _ ha
  rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  exact ok
 rw [initial_eq,MachineState.getMem_setReg,inputs,
  hi 80 (bytes sig) (by rw [length_bytes]; decide),
  hi 32 (bytes pk) (by rw [length_bytes]; decide),
  hi 48 (bytes m) (by rw [length_bytes]; decide)]
 rw [show word (dataBase im+8*k)=word (dataBase im) + word (8*k) from
  (BitVec.ofNat_add_ofNat _ _).symm]
 exact word_read initialMachine _ _ k (by
  rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  exact small) h
end A156.Clock.Local.Data
end
section
namespace A156.Clock.Local.Data
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon
theorem above (s : MachineState) (base : Word) (bs : List Byte) (a : Word)
   (bound : a.toNat < base.toNat) (safe : base.toNat + bs.length ≤ 2^64) :
   (s.writeBytesAsWords base bs).getMem a=s.getMem a:=by
 apply getMem_writeBytesAsWords_ne
 intro k hk he
 have eq:=congrArg BitVec.toNat he
 rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 8*k < 2^64 by omega),
     Nat.mod_eq_of_lt (by omega)] at eq
 omega
def raw {n : Nat} (v : Bytes n) (k : Nat) : Word :=
  bytesToWordLE (((bytes v).drop (8*k)).take 8)
variable (key sign im : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2736)
theorem sig_raw (addr : dataBase im = 0xfee820) (len : im.data.length = 71640) (k : Nat) (lt : k < 343) :
   (initialState (submitted (impl key sign im)) .verify (m,pk,sig)).getMem
     (word (80+8*k))=raw sig k:=by
 by_cases hk : k = 342
 · subst k
   rw [initial_eq,MachineState.getMem_setReg,inputs,
     below _ _ (bytes sig) _ (by rw [length_bytes]; decide),
     below _ _ (bytes pk) _ (by rw [length_bytes]; decide),
     below _ _ (bytes m) _ (by rw [length_bytes]; decide),
     above _ _ _ _ (by rw [addr]; decide) (by rw [addr,len]; decide),
     raw,List.drop_eq_nil_of_le (by rw [length_bytes])]
   rfl
 rw [initial_eq,MachineState.getMem_setReg,inputs,
     show word (80+8*k)=word 80 + word (8*k) from (BitVec.ofNat_add_ofNat _ _).symm]
 exact word_read _ (word 80) (bytes sig) k (by rw [length_bytes]; decide)
   (by rw [length_bytes]; omega)
theorem pk_raw (k : Nat) (lt : k < 2) :
   (initialState (submitted (impl key sign im)) .verify (m,pk,sig)).getMem
     (word (32+8*k))=raw pk k:=by
 have addr : (word (32+8*k)).toNat < (word 80).toNat:=by
   change (word (32+8*k)).toNat < 80
   rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
   omega
 rw [initial_eq,MachineState.getMem_setReg,inputs,
     above _ (word 80) (bytes sig) _ addr (by rw [length_bytes]; decide),
     show word (32+8*k)=word 32 + word (8*k) from (BitVec.ofNat_add_ofNat _ _).symm]
 exact word_read _ (word 32) (bytes pk) k (by rw [length_bytes]; decide)
   (by rw [length_bytes]; omega)
theorem msg_raw (k : Nat) (lt : k < 4) :
   (initialState (submitted (impl key sign im)) .verify (m,pk,sig)).getMem
     (word (48+8*k))=raw m k:=by
 have addr : (word (48+8*k)).toNat < (word 80).toNat:=by
   change (word (48+8*k)).toNat < 80
   rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
   omega
 have addr' : (word 32).toNat + (bytes pk).length ≤ (word (48+8*k)).toNat := by
   rw [length_bytes]
   change 32+16 ≤ (word (48+8*k)).toNat
   rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
   omega
 rw [initial_eq,MachineState.getMem_setReg,inputs,
     above _ (word 80) (bytes sig) _ addr (by rw [length_bytes]; decide),
     below _ _ _ _ addr',
     show word (48+8*k)=word 48 + word (8*k) from (BitVec.ofNat_add_ofNat _ _).symm]
 exact word_read _ (word 48) (bytes m) k (by rw [length_bytes]; decide)
   (by rw [length_bytes]; omega)
end A156.Clock.Local.Data
end
section
namespace A156.Clock.Local.Data
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon
theorem extractByte_getLsbD (w : Word) (pos i : Nat) :
  (extractByte w pos).getLsbD i=(decide (i < 8) && w.getLsbD (pos * 8 + i)):=by
 unfold extractByte
 simp only [BitVec.truncate_eq_setWidth,BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,
  Nat.add_comm]
theorem extractByte_bytesToWordLE (bs : List (BitVec 8)) (j : Nat) (hj : j < 8) :
   extractByte (bytesToWordLE bs) j=bs[j]?.getD 0:=by
 unfold bytesToWordLE
 have hsh_lt : ∀ (b : BitVec 8) (c : Word) (k : Nat),c.toNat < 64→ k < 64→
     ((b.zeroExtend 64) <<< c).getLsbD k =
       if c.toNat ≤ k∧k < c.toNat + 8 then b.getLsbD (k - c.toNat) else false:=by
   intro b c k hc hk
   simp only [BitVec.shiftLeft_eq',BitVec.getLsbD_shiftLeft,BitVec.truncate_eq_setWidth,
     BitVec.getLsbD_setWidth,hk,decide_true,Bool.true_and]
   by_cases h1 : c.toNat ≤ k
   · by_cases h2 : k < c.toNat + 8
     · simp [h1,h2,show ¬ (k < c.toNat) by omega,show k - c.toNat < 64 by omega]
     · simp [h1,h2,show ¬ (k < c.toNat) by omega,BitVec.getLsbD_of_ge b (k - c.toNat) (by omega)]
   · simp [h1,show k < c.toNat by omega]
 have h0 : ∀ (b : BitVec 8) (k : Nat),k < 64→
     (b.zeroExtend 64).getLsbD k=if k < 8 then b.getLsbD k else false:=by
   intro b k hk
   simp only [BitVec.truncate_eq_setWidth,BitVec.getLsbD_setWidth,hk,decide_true,Bool.true_and]
   by_cases h : k < 8
   · simp [h]
   · simp [h,BitVec.getLsbD_of_ge b k (by omega)]
 apply BitVec.eq_of_getLsbD_eq; intro i hi
 rw [extractByte_getLsbD]; simp only [hi,decide_true,Bool.true_and,BitVec.getLsbD_or]
 have hk : j * 8 + i < 64:=by omega
 rw [h0 _ _ hk, hsh_lt _ (8 : Word) _ (by decide) hk, hsh_lt _ (16 : Word) _ (by decide) hk,
   hsh_lt _ (24 : Word) _ (by decide) hk,hsh_lt _ (32 : Word) _ (by decide) hk,
   hsh_lt _ (40 : Word) _ (by decide) hk,hsh_lt _ (48 : Word) _ (by decide) hk,
   hsh_lt _ (56 : Word) _ (by decide) hk]
 rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
   (simp only [show (8 : Word).toNat=8 from rfl,show (16 : Word).toNat=16 from rfl,
     show (24 : Word).toNat=24 from rfl,show (32 : Word).toNat=32 from rfl,
     show (40 : Word).toNat=40 from rfl,show (48 : Word).toNat=48 from rfl,
     show (56 : Word).toNat=56 from rfl]; interval_cases i <;> simp)
theorem byte_eq {n : Nat} (v : Bytes n) (k : Nat) :
    (bytes v)[k]?.getD 0 = v.extractLsb' (8*k) 8 := by
  by_cases h : k < n
  · rw [List.getElem?_eq_getElem (show k < (bytes v).length by rw [length_bytes]; exact h)]
    simp only [bytes,Option.getD_some,List.getElem_map,List.getElem_range]
  rw [List.getElem?_eq_none (show (bytes v).length ≤ k by rw [length_bytes]; omega),
    Option.getD_none]
  symm
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb',BitVec.getLsbD_of_ge v _ (by omega)]
  simp
theorem raw_eq {n : Nat} (v : Bytes n) (k : Nat) :
    raw v k = v.extractLsb' (64*k) 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have eq : extractByte (raw v k) (i/8) = v.extractLsb' (8*(8*k+i/8)) 8 := by
    rw [raw,extractByte_bytesToWordLE _ _ (by omega),
        List.getElem?_take_of_lt (by omega : i/8 < 8),List.getElem?_drop,byte_eq]
  have hh:=congrArg (fun b ↦ b.getLsbD (i%8)) eq
  have hn : i%8 < 8:=by omega
  rw [extractByte_getLsbD,BitVec.getLsbD_extractLsb'] at hh
  simp only [hn,decide_true,Bool.true_and] at hh
  rw [BitVec.getLsbD_extractLsb',show decide (i < 64)=true from decide_eq_true hi,
    Bool.true_and]
  rwa [show i/8*8 + i%8=i by omega,show 8*(8*k+i/8)+i%8=64*k+i by omega] at hh
theorem raw_half {n : Nat} (v : Bytes n) (i : Nat) :
    extractWord32 (raw v (i/2)) (i%2) = v.extractLsb' (32*i) 32 := by
  rw [raw_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [extractWord32,BitVec.truncate_eq_setWidth,BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight,BitVec.getLsbD_extractLsb',hj,decide_true,Bool.true_and]
  simp only [show i%2*32+j < 64 by omega,
    decide_true,Bool.true_and]
  congr 1
  omega
theorem raw_limb {n : Nat} (v : Bytes n) (i : Nat) :
    (extractWord32 (raw v (i/2)) (i%2)).toNat=Vector156.limb v.toNat i:=by
  rw [raw_half,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,
      Vector156.limb,R1R2.Wire.base,Nat.pow_mul]
end A156.Clock.Local.Data
end
section
namespace A156.Clock.Local.Data
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon
theorem size : verifyImage.data.length=71640:=by
 change (fields 8 verifyImageData).length=_
 rw [fields_length]
 decide +kernel
attribute [local irreducible] verifyImage
theorem base : dataBase verifyImage=0xfee820:=by
 rw [dataBase,size]
 rfl
def start (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2736) :=
 initialState (submitted (impl key sign verifyImage)) .verify (m,pk,sig)
theorem stack (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2736) :
  (start key sign m pk sig).getReg .x2=word 0xfee820:=by
 rw [start,loaded_sp,base]
theorem at_start (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2736)
  (k : Nat) (h : 8*k < 71640) :
  (start key sign m pk sig).getMem (word (0xfee820 + 8*k)) =
   bytesToWordLE ((verifyImage.data.drop (8*k)).take 8):=by
 have inside : 8*k < verifyImage.data.length:=size.symm ▸ h
 have above : 2828 ≤ dataBase verifyImage:=by rw [base]; decide
 have small : dataBase verifyImage + verifyImage.data.length + 8 < 2^64:=by
  rw [base,size]
  decide
 have ok:=load_point key sign verifyImage m pk sig k inside above small
 rw [base] at ok
 exact ok
end A156.Clock.Local.Data
end
section
namespace A156.Clock.Local.Data
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon
def slot (l j : Nat):=29 + 6*l + j
def address (l j : Nat):=word (0xfee820 + 8 * slot l j)
def cost (l : Nat):=if l=0 then 439 else if l=1 then 392 else if l=2 then 438 else 394
def carry (l : Nat):=if l=0 then 52198 else if l=1 then 56686 else if l=2 then 53482 else 54214
def firstNode (l : Nat):=if l=0 then 45 else if l=1 then 66 else if l=2 then 88 else 109
def threshold (l : Nat):=if l=0 then 512 else if l=1 then 960 else if l=2 then 512 else 312
def rowStride (_l : Nat) : Nat := 1
def coefficients (l : Nat):=if l=0 then 0xffbd30 else if l=1 then 0xff73c8 else if l=2 then 0xffbd30 else 0xff73c8
def splits (l : Nat):=if l=0 then 0xff34b8 else if l=1 then 0xff8088 else if l=2 then 0xffcb48 else 0xffe718
def record (l j : Nat) : Word :=
 word (match j with
   | 0=>width l + 2^32 * digits l
   | 1=>cost l + 2^32 * carry l
   | 2=>firstNode l + 2^32 * height l
   | 3=>threshold l + 2^32 * rowStride l
   | 4=>coefficients l
   | _=>splits l)
theorem named_bytes : ∀ l : Fin 4,∀ j : Fin 6,
  bytesToWordLE ((verifyImage.data.drop (8*slot l.val j.val)).take 8)=record l.val j.val:=by
 decide +kernel
def Records (s : MachineState) :=
 ∀ l j : Nat,l < 4→ j < 6→ s.getMem (address l j)=record l j
theorem initial_records (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey)
  (sig : Bytes 2736) : Records (start key sign m pk sig):=by
 intro l j hl hj
 unfold address
 rw [at_start _ _ _ _ _ _ (by unfold slot; omega)]
 exact named_bytes ⟨l,hl⟩ ⟨j,hj⟩
end A156.Clock.Local.Data
end
section
namespace A156.Clock.Local.Data
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon
open ShrincsGolfCandidate.M167_2832.Machine.Rv
def Stored {n : Nat} (s : MachineState) (base : Nat) (v : Bytes n) : Prop :=
  ∀ k,8*k < n + (min 1 (n/2736)) → s.getMem (word (base+8*k))=raw v k
theorem Stored.keep {n base : Nat} {s t : MachineState} {v : Bytes n}
    (cur : Stored s base v)
    (stable : ∀ k,8*k < n + (min 1 (n/2736)) → t.getMem (word (base+8*k))=s.getMem (word (base+8*k))) :
    Stored t base v:=fun k h ↦ (stable k h).trans (cur k h)
theorem Stored.limb {n a : Nat} {s : MachineState} {v : Bytes n}
    (cur : Stored s a v) (aligned : a % 8=0) (fits : a + n + 8 ≤ MEMORY_BYTES)
    (i : Nat) (inside : 8*(i/2) < n + (min 1 (n/2736))) :
    accessValid (word (a+4*i)) 4=true ∧
    (s.getWord32 (word (a+4*i))).toNat=Vector156.limb v.toNat i:=by
  unfold MEMORY_BYTES at fits
  have pos : (word (a+4*i)).toNat=a+4*i:=by
    rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have ha : alignToDword (word (a+4*i))=word (a+8*(i/2)):=by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat,pos,word,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show a+8*(i/2)<2^64 by omega)]
    omega
  have hb : byteOffset (word (a+4*i)) / 4=i%2:=by
    rw [byteOffset_eq,pos]
    omega
  constructor
  · simp only [accessValid,rangeValid,pos,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq]
    omega
  rw [MachineState.getWord32,ha,hb,cur _ (by omega)]
  exact raw_limb v i
variable (key sign im : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2736)
theorem buffers (addr : dataBase im = 0xfee820) (len : im.data.length = 71640) :
   let s:=initialState (submitted (impl key sign im)) .verify (m,pk,sig)
   Stored s 32 pk∧Stored s 48 m∧Stored s 80 sig :=
 ⟨fun k h ↦ pk_raw key sign im m pk sig k (by omega),
   fun k h ↦ msg_raw key sign im m pk sig k (by omega),
   fun k h ↦ sig_raw key sign im m pk sig addr len k (by omega)⟩
theorem pinned :
  let s:=start key sign m pk sig
  s.getReg .x2=word 0xfee820∧Records s ∧
   Stored s 32 pk∧Stored s 48 m∧Stored s 80 sig :=
 ⟨stack key sign m pk sig,initial_records key sign m pk sig,
  buffers key sign verifyImage m pk sig base size⟩
end A156.Clock.Local.Data
end
section
namespace A156.Clock.Cursor
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.DirectMeter A156.Images
open ShrincsGolfCandidate.M167_2832.Machine.Rv
inductive Tag
| before | prime | prep | start | between | stop | body | bump | rest | test | after
deriving DecidableEq,Repr
structure Data where
 primeAt : Nat
 reversed : Bool
 primeBy : Word
 xBase : Reg
 yBase : Reg
 x : Reg
 y : Reg
 xAt : Nat
 xOffset : Word
 yAt : Nat
 yOffset : Word
 bumpAt : Nat
 stride : Word
 testAt : Nat
 branchExit : Nat
 count : Nat
variable (d : Data)
def first : Tag:=if d.primeAt=0 then .start else .prime
def afterStart : Tag:=if d.xAt+4=d.yAt then .stop else .between
def primeSrc : Reg:=if d.reversed then d.yBase else d.xBase
def primeDst : Reg:=if d.reversed then d.xBase else d.yBase
def span : Word:=if d.reversed then -d.primeBy else d.primeBy
def delta (n : Nat):=BitVec.ofNat 64 n * d.stride
def mark (x : Word) : Tag :=
 let n:=x.toNat
 if n < 0x34fc then
  if n=0x1000∨n=0x1004∨(0x1010 ≤ n∧n ≤ 0x1060)
   then .before else .after
 else if n=d.primeAt then .prime
 else if n < d.xAt then if d.primeAt=0∨n < d.primeAt then .before else .prep
 else if n=d.xAt then .start
 else if n < d.yAt then .between
 else if n=d.yAt then .stop
 else if n < d.bumpAt then .body
 else if n=d.bumpAt then .bump
 else if n < d.testAt then .rest
 else if n=d.testAt then .test
 else if n < d.branchExit then .body
 else .after
def rule : Tag→ Rule Tag
 | .before => .pass [] [.before,first d,.after]
 | .prime => .alu (primeDst d) .add (.reg (primeSrc d)) (.imm d.primeBy) .prep
 | .prep => .pass [d.xBase,d.yBase] [.prep,.start,.after]
 | .start => .alu d.x .add (.reg d.xBase) (.imm d.xOffset) (afterStart d)
 | .between => .pass [d.x,d.yBase] [.between,.stop]
 | .stop => .alu d.y .add (.reg d.yBase) (.imm d.yOffset) .body
 | .body => .pass [d.x,d.y] [.body,.bump]
 | .bump => .alu d.x .add (.reg d.x) (.imm d.stride) .rest
 | .rest => .pass [d.x,d.y] [.rest,.test]
 | .test=>if d.branchExit=d.testAt+4 then .branch .ne d.x d.y .body .after
            else .branch .eq d.x d.y .after .body
 | .after => .pass [] [.after]
def plan : Plan Tag:=⟨mark d,rule d⟩
structure Valid : Prop where
 separate : d.x ≠ d.y
 origins : d.x ≠ d.yBase
 prime : if d.primeAt=0 then d.xBase=d.yBase∧span d=0 else d.xBase ≠ d.yBase
 nonempty : 0 < d.count
 width : span d + d.yOffset=d.xOffset + delta d d.count
 walks : ∀ j : Fin d.count,delta d (j.val+1) ≠ 0 ∧
     delta d (j.val+1)=d.stride + delta d j.val
def bases (s : MachineState) :=
 s.getReg d.yBase=s.getReg d.xBase + span d
def offset (s : MachineState) :=
 s.getReg d.yBase + d.yOffset=s.getReg d.x + delta d d.count
def gap (s : MachineState) (n : Nat) :=
 s.getReg d.y=s.getReg d.x + delta d n
def inv (q : Tag) (s : MachineState) (k : Nat) : Prop :=
 match q with
 | .before=>k=d.count
 | .prime=>k=d.count∧d.primeAt ≠ 0
 | .prep | .start=>k=d.count∧bases d s
 | .between | .stop=>k=d.count∧offset d s
 | .body | .bump=>0 < k∧k ≤ d.count∧gap d s k
 | .rest | .test => ∃ j,j < d.count∧k=j+1∧gap d s j
 | .after=>k=0
variable {d} {q r : Tag} {s t : MachineState} {k : Nat}
theorem paid (h : inv d q s k) : hit .test q ≤ k:=by
 by_cases hq : q = .test
 · subst q
   obtain ⟨j,_,rfl,_⟩:=h
   exact Nat.succ_le_succ (Nat.zero_le j)
 simp [hit,hq]
theorem primer (ok : Valid d) (nz : d.primeAt ≠ 0)
   (up : ∀ z,t.getReg z=if primeDst d=z then
     s.getReg (primeSrc d) + d.primeBy else s.getReg z) : bases d t:=by
 have sep:=ok.prime
 rw [if_neg nz] at sep
 by_cases rev : d.reversed=true
 · simp only [bases,up,primeDst,primeSrc,span,if_pos rev,if_neg sep]
   simp
 simp only [bases,up,primeDst,primeSrc,span,if_neg rev,if_neg (Ne.symm sep),if_true]
theorem compare (act : (rule d .test).holds s t r) :
   r=(if s.getReg d.x=s.getReg d.y then .after else .body) ∧
   ∀ z,t.getReg z=s.getReg z:=by
 simp only [rule] at act
 split at act <;> simp only [Rule.holds,CmpOp.eval] at act
 · by_cases he : s.getReg d.x=s.getReg d.y <;> simpa [he] using act
 simpa using act
theorem gap.keep (g : gap d s k)
  (up : ∀ z,z=d.x∨z=d.y→ t.getReg z=s.getReg z) : gap d t k:=by
 rw [gap,up _ (.inl rfl),up _ (.inr rfl)]
 exact g
theorem gap.zero (g : gap d s 0) : s.getReg d.x=s.getReg d.y:=by
 simpa [gap,delta] using g.symm
theorem gap.nonzero (g : gap d s (k+1)) (ok : Valid d) (hk : k < d.count) :
  s.getReg d.x ≠ s.getReg d.y:=by
 intro he
 have nz : delta d (k+1) ≠ 0:=(ok.walks ⟨k,hk⟩).1
 apply nz
 have hh:=he.trans g
 simpa using hh
theorem next (ok : Valid d) (h : inv d q s k) (act : (plan d).rule q |>.holds s t r) :
   ∃ k', inv d r t k' ∧ hit .test q + k' ≤ k := by
 cases q
 case test =>
   obtain ⟨j,hj,rfl,g⟩:=h
   obtain ⟨dst,up⟩:=compare act
   refine ⟨j,?_,by simp [hit]; omega⟩
   cases j with
   | zero =>
     rw [if_pos g.zero] at dst
     subst r
     rfl
   | succ j =>
     rw [if_neg (g.nonzero ok (by omega))] at dst
     subst r
     exact ⟨by omega,hj.le,g.keep (fun z _=>up z)⟩
 all_goals simp only [plan,rule,Rule.holds,List.mem_cons,List.not_mem_nil,or_false] at act
 case before =>
   change k=d.count at h
   rcases act.1 with rfl|rfl|rfl
   · exact ⟨k,h,by simp [hit]⟩
   · refine ⟨k,?_,by simp [hit]⟩
     unfold first
     split
     next nz =>
       have p:=ok.prime
       rw [if_pos nz] at p
       exact ⟨h,by simp [bases,p.1,p.2]⟩
     next nz=>exact ⟨h,nz⟩
   exact ⟨0,rfl,by simp [hit]⟩
 case prime =>
   obtain ⟨hk,nz⟩:=h
   obtain ⟨rfl,up⟩:=act
   exact ⟨k,⟨hk,primer ok nz up⟩,by simp [hit]⟩
 case prep =>
   obtain ⟨hk,g⟩:=h
   obtain ⟨dst,up⟩:=act
   have g' : bases d t := by rw [bases,up _ (.inl rfl),up _ (.inr rfl)]; exact g
   rcases dst with rfl|rfl|rfl
   · exact ⟨k,⟨hk,g'⟩,by simp [hit]⟩
   · exact ⟨k,⟨hk,g'⟩,by simp [hit]⟩
   exact ⟨0,rfl,by simp [hit]⟩
 case start =>
   obtain ⟨hk,g⟩:=h
   obtain ⟨rfl,up⟩:=act
   have g' : offset d t := by
     unfold bases at g
     rw [offset,up,if_neg ok.origins,up,if_pos rfl,g]
     change s.getReg d.xBase + span d + d.yOffset=s.getReg d.xBase + d.xOffset + delta d d.count
     rw [BitVec.add_assoc,ok.width,BitVec.add_assoc]
   unfold afterStart
   split <;> exact ⟨k,⟨hk,g'⟩,by simp [hit]⟩
 case between =>
   obtain ⟨hk,g⟩:=h
   obtain ⟨dst,up⟩:=act
   have g' : offset d t := by rw [offset,up _ (.inl rfl),up _ (.inr rfl)]; exact g
   rcases dst with rfl|rfl <;> exact ⟨k,⟨hk,g'⟩,by simp [hit]⟩
 case stop =>
   obtain ⟨hk,g⟩:=h
   obtain ⟨rfl,up⟩:=act
   subst k
   refine ⟨d.count,⟨ok.nonempty,le_rfl,?_⟩,by simp [hit]⟩
   rw [gap,up,if_pos rfl,up,if_neg (Ne.symm ok.separate)]
   exact g
 case body =>
   obtain ⟨lo,hi,g⟩:=h
   obtain ⟨dst,up⟩:=act
   rcases dst with rfl|rfl <;> exact ⟨k,⟨lo,hi,g.keep up⟩,by simp [hit]⟩
 case bump =>
   obtain ⟨lo,hi,g⟩:=h
   obtain ⟨rfl,up⟩:=act
   cases k with
   | zero=>contradiction
   | succ j =>
     refine ⟨j+1,⟨j,hi,rfl,?_⟩,by simp [hit]⟩
     rw [gap,up,if_neg ok.separate,up,if_pos rfl]
     have hd : delta d (j+1)=d.stride + delta d j:=(ok.walks ⟨j,hi⟩).2
     change s.getReg d.y=s.getReg d.x + d.stride + delta d j
     rw [BitVec.add_assoc,← hd]
     exact g
 case rest =>
   obtain ⟨j,hj,hk,g⟩:=h
   obtain ⟨dst,up⟩:=act
   rcases dst with rfl|rfl <;> exact ⟨k,⟨j,hj,hk,g.keep up⟩,by simp [hit]⟩
 case after =>
   obtain ⟨rfl,_⟩:=act
   exact ⟨0,rfl,by simp [hit]⟩
def rank (ok : Valid d) : Rank (plan d) .test:=⟨inv d,paid,next ok⟩
theorem bounds (ok : Valid d) (checked : (plan d).scan 4096 verifyImage.code=true)
  (start : mark d 4096 = .before) (dest : mark d (BitVec.ofNat 64 d.testAt) = .test)
  {im : Image} (code : im.code=verifyImage.code)
  (h : Hash) (fuel : Nat) (s : MachineState) (entry : s.pc=4096) :
  (seen h im fuel s).count d.testAt ≤ d.count:=by
 have hr : Ready s:=by intro e; rw [entry] at e; contradiction
 refine (plan d).bound code checked d.testAt dest (rank ok) h fuel s hr d.count ?_
 change inv d (mark d s.pc) s d.count
 rw [entry,start]
 rfl
end A156.Clock.Cursor
end
section
namespace A156.Clock.Local.Entry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Clock.Local.Data
shrincs_block to_decode:=pathRun {} verifyImage 0x34fc 24 4096 SymState.init
shrincs_block to_read:=pathRun {} verifyImage 0x3544 19 0x34fc SymState.init
end A156.Clock.Local.Entry
end
section
namespace A156.Clock.Local.Entry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Clock.Local.Data
def Outside (lo hi : Nat) (s t : MachineState) : Prop :=
 ∀ a : Word,a.toNat < lo∨hi ≤ a.toNat→ t.getMem a=s.getMem a
theorem framed {s : MachineState} {lo hi : Nat} (r : Result)
    (inside : ∀ p ∈ r.st.mem,lo ≤ (p.1.eval s).toNat∧(p.1.eval s).toNat < hi) :
    Outside lo hi s (r.toState s):=by
  intro a ha
  apply memEval_frame
  intro p hp he
  obtain ⟨hl,hu⟩:=inside p hp
  rw [he] at ha
  omega
theorem setup {stop pc : Word} {n : Nat} {r : Result}
    (path : pathRun {} verifyImage stop n pc .init=some r)
    {s : MachineState} (start : s.pc=pc) (valid : r.obligs s) :
    Steps verifyImage s r.steps r.cycles (r.toState s):=by
  have proof:=(pathRun_sound {} verifyImage stop s n pc .init r path
    ((Oblig.all_iff _ _).mp valid)).1
  rwa [← start,SymState.init_toState] at proof
private theorem on_nil (P : Addr × E→ Prop) : (∀ x ∈ ([] : List (Addr × E)),P x) ↔ True:=by
 simp
def call (s : MachineState):=to_decode.res.toState s
def prep (s : MachineState):=to_read.res.toState s
theorem prologue (s : MachineState) (pc : s.pc=4096) (sp : s.getReg .x2=word 0xfee820) :
   Steps verifyImage s 23 23 (call s)∧Outside 0xfee7b8 0xfee820 s (call s):=by
 constructor
 · apply Steps.of_eq (setup to_decode pc ?_) rfl rfl
   simp only [Result.obligs,to_decode.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp]
   decide +kernel
 apply framed to_decode.res
 simp only [to_decode.res,List.forall_mem_cons,on_nil,Addr.eval,E.eval,sp]
 decide +kernel
theorem decoder (s : MachineState) (pc : s.pc=0x34fc) (sp : s.getReg .x2=word 0xfed3f0) :
   Steps verifyImage s 18 18 (prep s)∧Outside 0xfed3a0 0xfed3f0 s (prep s):=by
 constructor
 · apply Steps.of_eq (setup to_read pc ?_) rfl rfl
   simp only [Result.obligs,to_read.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp]
   decide +kernel
 apply framed to_read.res
 simp only [to_read.res,List.forall_mem_cons,on_nil,Addr.eval,E.eval,sp]
 decide +kernel
end A156.Clock.Local.Entry
end
section
namespace A156.Clock.Local.Entry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Clock.Local.Data
structure Called (s : MachineState) : Prop where
 pc : s.pc=0x34fc
 sp : s.getReg .x2=word 0xfed3f0
 ra : s.getReg .x1=word 0x1064
 src : s.getReg .x10=word 80
 dst : s.getReg .x11=word 0xfed5f0
 s0 : s.getReg .x8=word 0xfed5f0
structure Loaded (s : MachineState) : Prop where
 pc : s.pc=0x3544
 sp : s.getReg .x2=word 0xfed250
 ra : s.getReg .x1=word 0x1064
 t2 : s.getReg .x7=word 0xfeddef
 s0 : s.getReg .x8=word 0xfed5f0
 src : s.getReg .x10=word 80
 dst : s.getReg .x11=word 0xfed5f0
 hi : s.getReg .x12=word 2660
 aux : s.getReg .x13=word 0xfee260
 last : s.getReg .x14=word 2600
 tmp : s.getReg .x15=word 2127
 stop : s.getReg .x16=word 2824
 buf : s.getReg .x17=word 0xfed2fc
theorem plus {x y : Word} (h : x=y) (c : Word) : x+c=y+c :=
  congrArg (fun z ↦ z+c) h
theorem call_regs (s : MachineState) (sp : s.getReg .x2=word 0xfee820) :
  Called (call s) :=
 ⟨rfl,plus sp 0xffffffffffffebd0#64,rfl,rfl,
  plus sp 0xffffffffffffedd0#64,plus sp 0xffffffffffffedd0#64⟩
theorem prep_regs (s : MachineState) (r : Called s) :
  Loaded (prep s) :=
 ⟨rfl,plus r.sp 0xfffffffffffffe60#64,r.ra,plus r.dst 2047,r.s0,r.src,r.dst,
  plus r.src 2580,plus r.dst 3184,plus r.src 2520,plus r.src 2047,
  plus r.src 2744,plus r.sp 0xffffffffffffff0c#64⟩
structure Kept (s : MachineState) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2736) :
  Prop where
 records : Records s
 publicKey : Stored s 32 pk
 message : Stored s 48 m
 signature : Stored s 80 sig
theorem Kept.keep {s t : MachineState} {m : ShrincsGolf.Message} {pk : PublicKey} {sig : Bytes 2736}
    (live : Kept s m pk sig) {lo hi : Nat} (out : Outside lo hi s t)
    (small : 2828 ≤ lo) (large : hi ≤ 0xfee820) : Kept t m pk sig:=by
  constructor
  · intro l j hl hj
    rw [out]
    · exact live.records l j hl hj
    right
    rw [address,word,BitVec.toNat_ofNat]
    unfold slot
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · apply live.publicKey.keep
    intro k hk
    apply out
    left
    rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  · apply live.message.keep
    intro k hk
    apply out
    left
    rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  · apply live.signature.keep
    intro k hk
    apply out
    left
    rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
end A156.Clock.Local.Entry
end
section
namespace A156.Clock.Local.Entry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Clock.Local.Data
open A156.DirectMeter
variable (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2736)
def before_read:=prep (call (start key sign m pk sig))
theorem to_call :
  let s:=start key sign m pk sig
  Steps verifyImage s 23 23 (call s)∧Called (call s)∧Kept (call s) m pk sig:=by
 let s:=start key sign m pk sig
 have pc : s.pc=4096:=entry_pc (submitted (impl key sign verifyImage)) (m,pk,sig)
 obtain ⟨sp,tab,k,x,w⟩:=pinned key sign m pk sig
 have kept : Kept s m pk sig:=⟨tab,k,x,w⟩
 obtain ⟨path,frame⟩:=prologue s pc sp
 exact ⟨path,call_regs s sp,kept.keep frame (by decide) (by decide)⟩
theorem to_first_read :
  let s:=start key sign m pk sig
  let t:=before_read key sign m pk sig
  Steps verifyImage s 41 41 t∧Loaded t∧Kept t m pk sig:=by
 obtain ⟨pre,regs,kept⟩:=to_call key sign m pk sig
 obtain ⟨path,frame⟩:=decoder _ regs.pc regs.sp
 exact ⟨pre.trans path,prep_regs _ regs,kept.keep frame (by decide) (by decide)⟩
theorem execute (fuel : Nat) :
  Riscv.execute verifyImage (fuel+41) (start key sign m pk sig) =
   (fun r ↦ r.charge 41 0) <$> Riscv.execute verifyImage fuel (before_read key sign m pk sig) :=
 (to_first_read key sign m pk sig).1.execute fuel
theorem limbs (i : Nat) (inside : i < 686) :
  let t:=before_read key sign m pk sig
  accessValid (word (80+4*i)) 4=true ∧
   (t.getWord32 (word (80+4*i))).toNat=Vector156.limb (Vector156.little (Codec.emit sig)) i:=by
 have kept:=(to_first_read key sign m pk sig).2.2
 have e:=Codec.load_value (Codec.emit sig)
  (show (Codec.emit sig).length=2736 from Codec.octets_length _ _)
 rw [Codec.load_emit] at e
 rw [← e]
 exact kept.signature.limb (by decide) (by decide) i (by omega)
end A156.Clock.Local.Entry
end
section
namespace A156.Clock.Decode
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.DirectMeter A156.Images
open Cursor
def high : Cursor.Data:=Cursor.Data.mk 0 false 0 .x15 .x15 .x12 .x16
 0x3538 0x215 0x353c 0x2b9 0x355c 4 0x3564 0x3568 41
def suffix : Cursor.Data:=Cursor.Data.mk 0x352c true 0x471 .x13 .x7 .x28 .x7
 0x37f8 0x210 0x3800 0x6a5 0x380c 1 0x3814 0x3818 36
def nodes : Cursor.Data:=Cursor.Data.mk 0 false 0 .x2 .x2 .x12 .x29
 0x3860 4 0x3868 0x87 0x3898 1 0x38a4 0x3920 131
def path : Cursor.Data:=Cursor.Data.mk 0x3530 false 0x7ff .x10 .x15 .x10 .x11
 0x3920 0x7d0 0x3924 0x1d9 0x3950 8 0x3958 0x395c 65
end A156.Clock.Decode
end
section
namespace A156.EntryReads
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter A156.Yukon
open A156.Clock A156.Clock.Ratio A156.Clock.Local A156.Clock.Local.Data
open ShrincsGolfCandidate.M167_2832.Machine.Rv
theorem reach_ready {h : Hash} {im : Image} {start s : MachineState} {layer : Nat}
    (code : im.code=verifyImage.code) (pc0 : start.pc=4096)
    (hr : Reach h im start s layer) : Ready s:=by
  have hs : A156.DirectMeter.scan credit rows 4096 im.code=true:=code.symm ▸ direct_scan
  induction hr with
  | init=>intro hpc; rw [pc0] at hpc; cases hpc
  | ordinary _ read ok _ =>
    exact (normal_credit (A156.DirectMeter.fetched hs read) ok).1
  | hash _ read zero _ ih =>
    exact (hash_credit (A156.DirectMeter.fetched hs read) ih zero _).1
theorem reach_plan_inv {T : Type} [DecidableEq T] (p : Plan T)
    (valid : Scale.scan p 4096 verifyImage.code=true)
    (inv : T→ MachineState→ Nat→ Prop)
    {h : Hash} {im : Image} {start : MachineState}
    (code : im.code=verifyImage.code) (pc0 : start.pc=4096)
    (h0 : inv (p.mark start.pc) start 0)
    (hstep : ∀ s t layer,
      Reach h im start s layer→
      inv (p.mark s.pc) s layer→
      (p.rule (p.mark s.pc)).holds s t (p.mark t.pc)→
      inv (p.mark t.pc) t (follow layer s)) :
    ∀ {s layer},Reach h im start s layer→ inv (p.mark s.pc) s layer:=by
  have hc : Scale.scan p 4096 im.code=true:=code.symm ▸ valid
  intro s layer hr
  induction hr with
  | init=>exact h0
  | ordinary prev read ok ih =>
    have ha:=Scale.fetched p hc read
    exact hstep _ _ _ prev ih (Scale.ordinary p ha ok)
  | hash prev read zero _ ih =>
    have ha:=Scale.fetched p hc read
    have hready:=reach_ready code pc0 prev
    exact hstep _ _ _ prev ih (Scale.hashed p ha hready zero _)
namespace SP
inductive Tag
 | top | sub1 | mid1 | sub2 | sub3 | main
 | decEnter | dec | decExit | add1 | add2 | ep | add3
 deriving DecidableEq,Repr
def mark (p : Word) : Tag :=
 let a:=p.toNat
 if a=0x1010 then .sub1
 else if 0x1014 ≤ a∧a ≤ 0x1044 then .mid1
 else if a=0x1048 then .sub2
 else if a=0x104c then .sub3
 else if a=0x1070 then .add1
 else if a=0x1074 then .add2
 else if 0x1078 ≤ a∧a ≤ 0x10a8 then .ep
 else if a=0x10ac then .add3
 else if a=0x34fc then .decEnter
 else if 0x3500 ≤ a∧a ≤ 0x3b00 then .dec
 else if a=0x3b04 then .decExit
 else if a=0x1000∨a=0x1004∨a=0x1008∨a=0x100c∨a=0x10b0 then .top
 else .main
def rule : Tag→ Rule Tag
 | .top => .pass [.x2] [.top,.sub1]
 | .sub1 => .alu .x2 .add (.reg .x2) (.imm (signExtend12 (BitVec.ofNat 12 (4096 - 0x7f0)))) .mid1
 | .mid1 => .pass [.x2] [.mid1,.sub2]
 | .sub2 => .alu .x2 .add (.reg .x2) (.imm (signExtend12 (BitVec.ofNat 12 (4096 - 0x800)))) .sub3
 | .sub3 => .alu .x2 .add (.reg .x2) (.imm (signExtend12 (BitVec.ofNat 12 (4096 - 0x440)))) .main
 | .main => .pass [.x2] [.main,.decEnter,.add1]
 | .decEnter => .alu .x2 .add (.reg .x2) (.imm (signExtend12 (BitVec.ofNat 12 (4096 - 0x1a0)))) .dec
 | .dec => .pass [.x2] [.dec,.decExit]
 | .decExit => .alu .x2 .add (.reg .x2) (.imm (signExtend12 (BitVec.ofNat 12 0x1a0))) .main
 | .add1 => .alu .x2 .add (.reg .x2) (.imm (signExtend12 (BitVec.ofNat 12 0x7f0))) .add2
 | .add2 => .alu .x2 .add (.reg .x2) (.imm (signExtend12 (BitVec.ofNat 12 0x450))) .ep
 | .ep => .pass [.x2] [.ep,.add3]
 | .add3 => .alu .x2 .add (.reg .x2) (.imm (signExtend12 (BitVec.ofNat 12 0x7f0))) .top
def plan : Plan Tag:=⟨mark,rule⟩
theorem checked : Scale.scan plan 4096 verifyImage.code=true:=by decide +kernel
def val : Tag→ Word
 | .top | .sub1=>word 0xfee820
 | .mid1 | .sub2 | .ep | .add3=>word 0xfee030
 | .sub3=>word 0xfed830
 | .main | .decEnter=>word 0xfed3f0
 | .dec | .decExit=>word 0xfed250
 | .add1=>word 0xfed3f0
 | .add2=>word 0xfedbe0
theorem inv_holds (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2736)
   (h : Hash) {s : MachineState} {layer : Nat}
   (hr : Reach h verifyImage (Data.start key sign m pk sig) s layer) :
   s.getReg .x2=val (mark s.pc):=by
 have pc0 : (Data.start key sign m pk sig).pc=4096 :=
   entry_pc (submitted (impl key sign verifyImage)) (m,pk,sig)
 have sp0 : (Data.start key sign m pk sig).getReg .x2=word 0xfee820 :=
   (Data.pinned key sign m pk sig).1
 refine reach_plan_inv plan checked (fun q u _=>u.getReg .x2=val q) rfl pc0 ?_ ?_ hr
 · rw [pc0]; exact sp0
 · intro u t _ _ hu act
   dsimp only [plan] at hu act ⊢
   cases hq : mark u.pc <;>
     simp only [rule,hq,Rule.holds,List.mem_cons,List.not_mem_nil,or_false] at act hu
   case top =>
     rcases act.1 with hm | hm <;> (rw [hm]; exact (act.2 .x2 (by simp)).trans hu)
   case sub1 =>
     rw [act.1,act.2 .x2,if_pos rfl,Src.eval,Src.eval,hu]; decide
   case mid1 =>
     rcases act.1 with hm | hm <;> (rw [hm]; exact (act.2 .x2 (by simp)).trans hu)
   case sub2 =>
     rw [act.1,act.2 .x2,if_pos rfl,Src.eval,Src.eval,hu]; decide
   case sub3 =>
     rw [act.1,act.2 .x2,if_pos rfl,Src.eval,Src.eval,hu]; decide
   case main =>
     rcases act.1 with hm | hm | hm <;> (rw [hm]; exact (act.2 .x2 (by simp)).trans hu)
   case decEnter =>
     rw [act.1,act.2 .x2,if_pos rfl,Src.eval,Src.eval,hu]; decide
   case dec =>
     rcases act.1 with hm | hm <;> (rw [hm]; exact (act.2 .x2 (by simp)).trans hu)
   case decExit =>
     rw [act.1,act.2 .x2,if_pos rfl,Src.eval,Src.eval,hu]; decide
   case add1 =>
     rw [act.1,act.2 .x2,if_pos rfl,Src.eval,Src.eval,hu]; decide
   case add2 =>
     rw [act.1,act.2 .x2,if_pos rfl,Src.eval,Src.eval,hu]; decide
   case ep =>
     rcases act.1 with hm | hm <;> (rw [hm]; exact (act.2 .x2 (by simp)).trans hu)
   case add3 =>
     rw [act.1,act.2 .x2,if_pos rfl,Src.eval,Src.eval,hu]; decide
end SP
def expectedSP (pc : Word) : Word:=SP.val (SP.mark pc)
theorem sp_at_pc (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2736)
  (h : Hash) {s : MachineState} {layer : Nat}
  (hr : Reach h verifyImage (Data.start key sign m pk sig) s layer) :
  s.getReg .x2=expectedSP s.pc :=
 SP.inv_holds key sign m pk sig h hr
theorem sp_main (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2736)
  (h : Hash) {s : MachineState} {layer : Nat}
  (hr : Reach h verifyImage (Data.start key sign m pk sig) s layer)
  (hm : 0x10b4 ≤ s.pc.toNat∧s.pc.toNat ≤ 0x34fc) :
  s.getReg .x2=word 0xfed3f0:=by
 have hsp:=sp_at_pc key sign m pk sig h hr
 unfold expectedSP SP.mark at hsp
 have h0 : s.pc.toNat ≠ 0x1010:=by omega
 have h1 : ¬ (0x1014 ≤ s.pc.toNat∧s.pc.toNat ≤ 0x1044):=by omega
 have h2 : s.pc.toNat ≠ 0x1048:=by omega
 have h3 : s.pc.toNat ≠ 0x104c:=by omega
 have h4 : s.pc.toNat ≠ 0x1070:=by omega
 have h5 : s.pc.toNat ≠ 0x1074:=by omega
 have h6 : ¬ (0x1078 ≤ s.pc.toNat∧s.pc.toNat ≤ 0x10a8):=by omega
 have h7 : s.pc.toNat ≠ 0x10ac:=by omega
 have h8 : ¬ (0x3500 ≤ s.pc.toNat∧s.pc.toNat ≤ 0x3b00):=by omega
 have h9 : s.pc.toNat ≠ 0x3b04:=by omega
 have h10 : ¬ (s.pc.toNat=0x1000∨s.pc.toNat=0x1004∨s.pc.toNat=0x1008 ∨
   s.pc.toNat=0x100c∨s.pc.toNat=0x10b0):=by omega
 simp only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,↓reduceIte] at hsp
 split at hsp <;> exact hsp
theorem sp_dec (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2736)
   (h : Hash) {s : MachineState} {layer : Nat}
   (hr : Reach h verifyImage (Data.start key sign m pk sig) s layer)
   (hd : (0x3500 ≤ s.pc.toNat∧s.pc.toNat ≤ 0x3b00)∨s.pc.toNat=0x3b04) :
   s.getReg .x2=word 0xfed250:=by
 have hsp:=sp_at_pc key sign m pk sig h hr
 unfold expectedSP SP.mark at hsp
 have h0 : s.pc.toNat ≠ 0x1010:=by omega
 have h1 : ¬ (0x1014 ≤ s.pc.toNat∧s.pc.toNat ≤ 0x1044):=by omega
 have h2 : s.pc.toNat ≠ 0x1048:=by omega
 have h3 : s.pc.toNat ≠ 0x104c:=by omega
 have h4 : s.pc.toNat ≠ 0x1070:=by omega
 have h5 : s.pc.toNat ≠ 0x1074:=by omega
 have h6 : ¬ (0x1078 ≤ s.pc.toNat∧s.pc.toNat ≤ 0x10a8):=by omega
 have h7 : s.pc.toNat ≠ 0x10ac:=by omega
 have h8 : s.pc.toNat ≠ 0x34fc:=by omega
 simp only [h0,h1,h2,h3,h4,h5,h6,h7,h8,↓reduceIte] at hsp
 rcases hd with h1' | h2'
 · simp only [h1',and_self,↓reduceIte] at hsp; exact hsp
 · simp only [h2',↓reduceIte] at hsp; exact hsp
end A156.EntryReads
end
section
namespace A156.Clock.Local
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter
open A156.Clock.Ratio
abbrev Rate:=MachineState→ Nat→ Nat
abbrev Snapshot:=MachineState × Nat
def amount (w : Rate) (xs : List Snapshot):=(xs.map fun x=>w x.1 x.2).sum
def observe (target : Nat) : Rate:=fun s _=>if s.pc.toNat == target then 1 else 0
def entry (f : Nat→ Nat) : Rate:=fun s l=>if s.pc=0x2748 then f l else 0
def zero : Rate:=fun _ _=>0
def trace (h : Hash) (im : Image) : Nat→ MachineState→ Nat→ List Snapshot
 | 0,_,_=>[]
 | fuel+1,s,l =>
   match fetch im s with
   | none=>[]
   | some (.base .ECALL) =>
       (s,l) :: (if s.getReg .x5=0 && hashArgumentsValid s then
         trace h im fuel (writeHash s (h (hashInput s))) (follow l s)
       else [])
   | some i => (s,l) :: (match ordinaryStep s i with
       | none=>[]
       | some t=>trace h im fuel t (follow l s))
@[simp] theorem nil_amount (w : Rate) : amount w []=0:=rfl
@[simp] theorem cons_amount (w : Rate) (s : MachineState) (l : Nat) (xs : List Snapshot) :
  amount w ((s,l)::xs)=w s l + amount w xs:=rfl
@[simp] theorem no_pay (xs : List Snapshot) : amount zero xs=0:=by simp [amount,zero]
theorem counted (a : Nat) (h : Hash) (im : Image) (n : Nat) (s : MachineState) (l : Nat) :
   amount (observe a) (trace h im n s l)=(seen h im n s).count a:=by
 induction n generalizing s l with
 | zero=>simp [trace,seen]
 | succ n ih =>
   rw [trace,seen]
   cases hf : fetch im s with
   | none=>simp
   | some i =>
     rcases Classical.em (i = .base .ECALL) with he|he
     · subst i
       by_cases hv : (s.getReg .x5=0 && hashArgumentsValid s)=true
       · simp only [hv,if_true,cons_amount,ih,List.count_cons]
         exact Nat.add_comm _ _
       · simp only [if_neg hv,cons_amount,nil_amount,List.count_cons,List.count_nil,zero_add,add_zero]
         rfl
     · split
       · contradiction
       · next e=>exact (he (Option.some.inj e)).elim
       next _ eq =>
         cases eq
         cases ho : ordinaryStep s i with
         | none =>
           simp only [ho,cons_amount,nil_amount,List.count_cons,List.count_nil,
             zero_add,add_zero]
           rfl
         | some t =>
           simp only [ho,cons_amount,ih,List.count_cons]
           exact Nat.add_comm _ _
variable {T : Type} [DecidableEq T] {p : Plan T}
structure Policy (p : Plan T) where
 require : T→ Nat→ MachineState→ Prop
 move : T→ Nat→ MachineState→ Nat
 debit : T→ Nat→ Nat
 refill : T→ Nat→ Nat
structure Sound (pol : Policy p) (cost income : Rate) : Prop where
 bind : ∀ s l,LocalReads s l→
  pol.require (p.mark s.pc) l s∧pol.move (p.mark s.pc) l s=follow l s ∧
  cost s l ≤ pol.debit (p.mark s.pc) l∧pol.refill (p.mark s.pc) l ≤ income s l
structure Balance (pol : Policy p) where
 inv : T→ Nat→ MachineState→ Nat→ Prop
 pay : ∀ {q l s k},inv q l s k→ pol.require q l s→
   pol.debit q l ≤ k + pol.refill q l
 next : ∀ {q l s k r t},inv q l s k→ pol.require q l s→ (p.rule q).holds s t r→
   ∃ k', inv r (pol.move q l s) t k' ∧ pol.debit q l + k' ≤ k + pol.refill q l
theorem ascend {im : Image} (code : im.code=verifyImage.code)
    (valid : Scale.scan p 4096 verifyImage.code=true)
    {pol : Policy p} {cost income : Rate} (sound : Sound pol cost income)
    (bal : Balance pol) (h : Hash) {start : MachineState} (obs : Disciplined h im start)
    (n : Nat) (s : MachineState) (l : Nat) (hr : Ready s) (reachable : Reach h im start s l)
    (k : Nat) (hi : bal.inv (p.mark s.pc) l s k) :
    amount cost (trace h im n s l) ≤ k + amount income (trace h im n s l):=by
  have hs : A156.DirectMeter.scan credit rows 4096 im.code=true:=code.symm ▸ direct_scan
  have hc : Scale.scan p 4096 im.code=true:=code.symm ▸ valid
  induction n generalizing s l k with
  | zero=>simp [trace]
  | succ n ih =>
    obtain ⟨req,mv,fee,grant⟩:=sound.bind s l (obs s l reachable)
    have paid:=bal.pay hi req
    rw [trace]
    cases hf : fetch im s with
    | none=>simp
    | some i =>
      have ha:=Scale.fetched p hc hf
      have hg:=A156.DirectMeter.fetched hs hf
      rcases Classical.em (i = .base .ECALL) with he|he
      · subst i
        by_cases hv : (s.getReg .x5=0 && hashArgumentsValid s)=true
        · have hz:=of_decide_eq_true (Bool.and_eq_true_iff.mp hv).1
          have step:=hash_credit hg hr hz (h (hashInput s))
          obtain ⟨k',hi',drop⟩:=bal.next hi req (Scale.hashed p ha hr hz (h (hashInput s)))
          rw [mv] at hi'
          have tail := ih _ _ step.1 (.hash reachable hf hz (Bool.and_eq_true_iff.mp hv).2) k' hi'
          simp only [hv,if_true,cons_amount]
          omega
        · simp only [if_neg hv,cons_amount,nil_amount]
          omega
      · split
        · contradiction
        · next e=>exact (he (Option.some.inj e)).elim
        next _ eq =>
          cases eq
          cases ho : ordinaryStep s i with
          | none=>simp only [cons_amount,nil_amount]; omega
          | some t =>
            have step:=normal_credit hg ho
            obtain ⟨k',hi',drop⟩:=bal.next hi req (Scale.ordinary p ha ho)
            rw [mv] at hi'
            have tail := ih _ _ step.1 (.ordinary reachable hf ho) k' hi'
            simp only [cons_amount]
            omega
theorem account {im : Image} (code : im.code=verifyImage.code)
    (valid : Scale.scan p 4096 verifyImage.code=true)
    {pol : Policy p} {cost income : Rate} (sound : Sound pol cost income)
    (bal : Balance pol) (h : Hash) (n : Nat) (s : MachineState)
    (pc : s.pc=4096) (obs : Disciplined h im s) (k : Nat)
    (hi : bal.inv (p.mark 4096) 0 s k) :
    amount cost (trace h im n s 0) ≤ k + amount income (trace h im n s 0):=by
  have hr : Ready s:=by intro e; rw [pc] at e; contradiction
  exact ascend code valid sound bal h obs n s 0 hr .init k (by rwa [pc])
theorem observe_at {a : Nat} {tag : T} (atSite : p.mark (BitVec.ofNat 64 a)=tag)
    (s : MachineState) (l : Nat) : observe a s l ≤ hit tag (p.mark s.pc):=by
  unfold observe
  split
  next he =>
    have hp : s.pc=BitVec.ofNat 64 a:=by rw [← beq_iff_eq.mp he]; simp
    simp [hp,atSite,hit]
  exact Nat.zero_le _
end A156.Clock.Local
end
section
namespace A156.Clock.Local.Order
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter
open A156.Clock.Ratio ShrincsGolfCandidate.M167_2832.Machine.Rv
inductive Tag | before | start | live | loaded | restored | limit | branch | after
deriving DecidableEq,Repr
def mark (pc : Word) : Tag :=
 if pc=0x2748 then .start
 else if pc=0x3364 then .branch
 else if pc=0x3278∨pc=0x32f0 then .loaded
 else if pc.toNat=0x3360 then .limit
 else if 0x32f0 < pc.toNat∧pc.toNat < 0x3360 then .restored
 else if 0x2748 < pc.toNat∧pc.toNat < 0x32f0  ∨ 0x3b0c ≤ pc.toNat ∧ pc.toNat < 0x4000 then .live
 else if pc.toNat=0x1000∨pc.toNat=0x1004∨0x1010 ≤ pc.toNat∧pc.toNat < 0x1070 ∨
   0x10b4 ≤ pc.toNat∧pc.toNat < 0x2748∨0x34fc ≤ pc.toNat then .before
 else .after
def rule : Tag→ Rule Tag
| .before => .pass [] [.before,.start,.after]
| .start => .pass [] [.live]
| .live => .pass [] [.live,.loaded,.after]
| .loaded => .pass [.x28] [.restored]
| .restored => .pass [.x28] [.restored,.limit]
| .limit => .alu .x10 .add (.reg .x0) (.imm 4) .branch
| .branch => .branch .ne .x28 .x10 .start .after
| .after => .pass [] [.after]
def plan : Plan Tag:=⟨mark,rule⟩
theorem checked : Scale.scan plan 4096 verifyImage.code=true:=by decide +kernel
end A156.Clock.Local.Order
end
section
namespace A156.Clock.Local.Order
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter
open A156.Clock.Ratio ShrincsGolfCandidate.M167_2832.Machine.Rv
def policy (f : Nat→ Nat) : Policy plan where
 require q l s:=q = .loaded→ s.getReg .x28=word (l+1)
 move q l s:=if q = .branch then (s.getReg .x28).toNat else l
 debit q l:=if q = .start then f l else 0
 refill _ _:=0
theorem starts (pc : Word) : mark pc = .start ↔ pc=0x2748:=by
 simp [mark,ite_eq_iff]
theorem ends (pc : Word) : mark pc = .branch ↔ pc=0x3364:=by
 by_cases e : pc=0x3364
 · subst pc; decide +kernel
 simp [mark,ite_eq_iff]
 intro hp; subst pc; decide
theorem loaded (pc : Word) (e : mark pc = .loaded) : pc=0x3278∨pc=0x32f0:=by
 simp [mark,ite_eq_iff] at e
 by_cases hx : pc=0x3278
 · exact Or.inl hx
 exact Or.inr (e.2.2 hx)
theorem sound (f : Nat→ Nat) : Sound (policy f) (entry f) zero:=by
 constructor
 intro s l obs
 simp only [policy,plan,entry,zero,starts,ends]
 exact ⟨fun e=>obs.reload (loaded _ e),rfl,le_rfl,le_rfl⟩
end A156.Clock.Local.Order
end
section
namespace A156.Clock.Local.Order
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter
open A156.Clock.Ratio ShrincsGolfCandidate.M167_2832.Machine.Rv
def future (f : Nat→ Nat) : Nat→ Nat
| 0=>f 0 + (f 1 + (f 2 + f 3))
| 1=>f 1 + (f 2 + f 3)
| 2=>f 2 + f 3
| 3=>f 3
| _=>0
theorem advance (f : Nat→ Nat) (l : Nat) (h : l < 4) :
  future f l=f l + future f (l+1):=by
 interval_cases l <;> simp [future]
theorem test : ∀ l : Fin 4,(word (l.val+1)).toNat=l.val+1 ∧
  CmpOp.ne.eval (word (l.val+1)) 4=decide (l.val+1 < 4):=by decide +kernel
def inv (f : Nat→ Nat) (q : Tag) (l : Nat) (s : MachineState) (k : Nat) :=
 match q with
 | .before | .start=>l < 4∧k=future f l
 | .live | .loaded=>l < 4∧k=future f (l+1)
 | .restored | .limit=>l < 4∧k=future f (l+1)∧s.getReg .x28=word (l+1)
 | .branch=>l < 4∧k=future f (l+1)∧s.getReg .x28=word (l+1)∧s.getReg .x10=4
 | .after=>k=0
variable {f : Nat→ Nat} {s t : MachineState} {q r : Tag} {k l : Nat}
theorem paid (h : inv f q l s k) (_ : (policy f).require q l s) :
   (policy f).debit q l ≤ k + (policy f).refill q l:=by
 by_cases he : q = .start
 · subst q
   obtain ⟨hl,rfl⟩:=h
   rw [advance f l hl]
   simp [policy]
 simp [policy,he]
theorem next (h : inv f q l s k) (read : (policy f).require q l s)
   (act : (plan.rule q).holds s t r) :
   ∃ k', inv f r ((policy f).move q l s) t k' ∧
     (policy f).debit q l + k' ≤ k + (policy f).refill q l := by
 cases q <;> simp only [plan,rule,Rule.holds,List.mem_cons,List.not_mem_nil,or_false] at act
 case before =>
   obtain ⟨hl,hk⟩:=h
   rcases act.1 with rfl|rfl|rfl
   · exact ⟨k,⟨hl,hk⟩,by simp [policy]⟩
   · exact ⟨k,⟨hl,hk⟩,by simp [policy]⟩
   exact ⟨0,rfl,by simp [policy]⟩
 case start =>
   obtain ⟨hl,hk⟩:=h
   obtain ⟨rfl,_⟩:=act
   exact ⟨future f (l+1),⟨hl,rfl⟩,by simp [policy,hk,advance f l hl]⟩
 case live =>
   obtain ⟨hl,hk⟩:=h
   rcases act.1 with rfl|rfl|rfl
   · exact ⟨k,⟨hl,hk⟩,by simp [policy]⟩
   · exact ⟨k,⟨hl,hk⟩,by simp [policy]⟩
   exact ⟨0,rfl,by simp [policy]⟩
 case loaded =>
   obtain ⟨hl,hk⟩:=h
   obtain ⟨rfl,up⟩:=act
   exact ⟨k,⟨hl,hk,(up _ rfl).trans (read rfl)⟩,by simp [policy]⟩
 case restored =>
   obtain ⟨hl,hk,he⟩:=h
   obtain ⟨dst,up⟩:=act
   rcases dst with rfl|rfl <;> exact ⟨k,⟨hl,hk,(up _ rfl).trans he⟩,by simp [policy]⟩
 case limit =>
   obtain ⟨hl,hk,he⟩:=h
   obtain ⟨rfl,up⟩:=act
   refine ⟨k,⟨hl,hk,?_,?_⟩,by simp [policy]⟩
   · rw [up,if_neg (by decide : Reg.x10 ≠ Reg.x28)]
     exact he
   rw [up,if_pos rfl]
   rfl
 case branch =>
   obtain ⟨hl,hk,he,h4⟩:=h
   obtain ⟨dst,_⟩:=act
   have asNat : (word (l+1)).toNat=l+1:=(test ⟨l,hl⟩).1
   have cmp : CmpOp.ne.eval (word (l+1)) 4=decide (l+1<4):=(test ⟨l,hl⟩).2
   rw [he,h4,cmp] at dst
   simp only [policy,he,asNat]
   by_cases more : l+1 < 4
   · simp only [more,decide_true,if_true] at dst
     subst r
     exact ⟨k,⟨more,hk⟩,by simp⟩
   simp only [more,decide_false] at dst
   subst r
   exact ⟨0,rfl,by simp⟩
 case after =>
   obtain ⟨rfl,_⟩:=act
   exact ⟨0,rfl,by simp [policy]⟩
def balance (f : Nat→ Nat) : Balance (policy f):=⟨inv f,paid,next⟩
theorem all_layers {im : Image} (code : im.code=verifyImage.code)
    (h : Hash) (n : Nat) (s : MachineState) (pc : s.pc=4096) (obs : Disciplined h im s)
    (f : Nat→ Nat) :
    amount (entry f) (trace h im n s 0) ≤ f 0 + (f 1 + (f 2 + f 3)):=by
  have price:=account code checked (sound f) (balance f) h n s pc obs (future f 0)
    (show 0 < 4∧future f 0=future f 0 from ⟨by decide,rfl⟩)
  simpa only [no_pay,add_zero,future] using price
end A156.Clock.Local.Order
end
