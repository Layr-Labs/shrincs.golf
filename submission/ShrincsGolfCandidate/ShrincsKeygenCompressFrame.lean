import ShrincsGolfCandidate.ShrincsKeygenCompressHelper
import ShrincsGolfCandidate.ShrincsRvBytes

/-! Symbolic words in the key-generation WOTS compression request. -/
namespace ShrincsGolfCandidate.ShrincsKeygenCompressFrame
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsKeygenCompressHelper
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def low32 (w : Word) : Word := (w.setWidth 32).signExtend 64
def high32 (w : Word) : Word := ((w >>> 32).setWidth 32).signExtend 64

def packedAddress (s : MachineState) : Bytes 10 :=
  (high32 (s.getMem 16770640#64) >>> 15).setWidth 8 ++
  (high32 (s.getMem 16770640#64) >>> 7).setWidth 8 ++
  (((s.getMem 16770616#64).setWidth 32).setWidth 64 |||
    (s.getMem 16770624#64 <<< 3) |||
    (low32 (s.getMem 16770632#64) <<< 39) |||
    (high32 (s.getMem 16770632#64) <<< 42) |||
    (low32 (s.getMem 16770640#64) <<< 51) |||
    (high32 (s.getMem 16770640#64) <<< 57))

def payload (s : MachineState) : Bytes 560 :=
  s.getMem 16770592#64 ++
  s.getMem 16770584#64 ++
  s.getMem 16770576#64 ++
  s.getMem 16770568#64 ++
  s.getMem 16770560#64 ++
  s.getMem 16770552#64 ++
  s.getMem 16770544#64 ++
  s.getMem 16770536#64 ++
  s.getMem 16770528#64 ++
  s.getMem 16770520#64 ++
  s.getMem 16770512#64 ++
  s.getMem 16770504#64 ++
  s.getMem 16770496#64 ++
  s.getMem 16770488#64 ++
  s.getMem 16770480#64 ++
  s.getMem 16770472#64 ++
  s.getMem 16770464#64 ++
  s.getMem 16770456#64 ++
  s.getMem 16770448#64 ++
  s.getMem 16770440#64 ++
  s.getMem 16770432#64 ++
  s.getMem 16770424#64 ++
  s.getMem 16770416#64 ++
  s.getMem 16770408#64 ++
  s.getMem 16770400#64 ++
  s.getMem 16770392#64 ++
  s.getMem 16770384#64 ++
  s.getMem 16770376#64 ++
  s.getMem 16770368#64 ++
  s.getMem 16770360#64 ++
  s.getMem 16770352#64 ++
  s.getMem 16770344#64 ++
  s.getMem 16770336#64 ++
  s.getMem 16770328#64 ++
  s.getMem 16770320#64 ++
  s.getMem 16770312#64 ++
  s.getMem 16770304#64 ++
  s.getMem 16770296#64 ++
  s.getMem 16770288#64 ++
  s.getMem 16770280#64 ++
  s.getMem 16770272#64 ++
  s.getMem 16770264#64 ++
  s.getMem 16770256#64 ++
  s.getMem 16770248#64 ++
  s.getMem 16770240#64 ++
  s.getMem 16770232#64 ++
  s.getMem 16770224#64 ++
  s.getMem 16770216#64 ++
  s.getMem 16770208#64 ++
  s.getMem 16770200#64 ++
  s.getMem 16770192#64 ++
  s.getMem 16770184#64 ++
  s.getMem 16770176#64 ++
  s.getMem 16770168#64 ++
  s.getMem 16770160#64 ++
  s.getMem 16770152#64 ++
  s.getMem 16770144#64 ++
  s.getMem 16770136#64 ++
  s.getMem 16770128#64 ++
  s.getMem 16770120#64 ++
  s.getMem 16770112#64 ++
  s.getMem 16770104#64 ++
  s.getMem 16770096#64 ++
  s.getMem 16770088#64 ++
  s.getMem 16770080#64 ++
  s.getMem 16770072#64 ++
  s.getMem 16770064#64 ++
  s.getMem 16770056#64 ++
  s.getMem 16770048#64 ++
  s.getMem 16770040#64

def compressQuery (s : MachineState) : Query :=
  ShrincsOracleWire.encode (n := 586) 0
    (payload s ++ packedAddress s ++ 0x2f2e2d2c2b2a29282726252423222120#128)

shrincs_expr word0 :=
  ((readMem {} ⟨none, 16769352⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word1 :=
  ((readMem {} ⟨none, 16769360⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word2 :=
  ((readMem {} ⟨none, 16769368⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word3 :=
  ((readMem {} ⟨none, 16769376⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word4 :=
  ((readMem {} ⟨none, 16769384⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word5 :=
  ((readMem {} ⟨none, 16769392⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word6 :=
  ((readMem {} ⟨none, 16769400⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word7 :=
  ((readMem {} ⟨none, 16769408⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word8 :=
  ((readMem {} ⟨none, 16769416⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word9 :=
  ((readMem {} ⟨none, 16769424⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word10 :=
  ((readMem {} ⟨none, 16769432⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word11 :=
  ((readMem {} ⟨none, 16769440⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word12 :=
  ((readMem {} ⟨none, 16769448⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word13 :=
  ((readMem {} ⟨none, 16769456⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word14 :=
  ((readMem {} ⟨none, 16769464⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word15 :=
  ((readMem {} ⟨none, 16769472⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word16 :=
  ((readMem {} ⟨none, 16769480⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word17 :=
  ((readMem {} ⟨none, 16769488⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word18 :=
  ((readMem {} ⟨none, 16769496⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word19 :=
  ((readMem {} ⟨none, 16769504⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word20 :=
  ((readMem {} ⟨none, 16769512⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word21 :=
  ((readMem {} ⟨none, 16769520⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word22 :=
  ((readMem {} ⟨none, 16769528⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word23 :=
  ((readMem {} ⟨none, 16769536⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word24 :=
  ((readMem {} ⟨none, 16769544⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word25 :=
  ((readMem {} ⟨none, 16769552⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word26 :=
  ((readMem {} ⟨none, 16769560⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word27 :=
  ((readMem {} ⟨none, 16769568⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word28 :=
  ((readMem {} ⟨none, 16769576⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word29 :=
  ((readMem {} ⟨none, 16769584⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word30 :=
  ((readMem {} ⟨none, 16769592⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word31 :=
  ((readMem {} ⟨none, 16769600⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word32 :=
  ((readMem {} ⟨none, 16769608⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word33 :=
  ((readMem {} ⟨none, 16769616⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word34 :=
  ((readMem {} ⟨none, 16769624⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word35 :=
  ((readMem {} ⟨none, 16769632⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word36 :=
  ((readMem {} ⟨none, 16769640⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word37 :=
  ((readMem {} ⟨none, 16769648⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word38 :=
  ((readMem {} ⟨none, 16769656⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word39 :=
  ((readMem {} ⟨none, 16769664⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word40 :=
  ((readMem {} ⟨none, 16769672⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word41 :=
  ((readMem {} ⟨none, 16769680⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word42 :=
  ((readMem {} ⟨none, 16769688⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word43 :=
  ((readMem {} ⟨none, 16769696⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word44 :=
  ((readMem {} ⟨none, 16769704⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word45 :=
  ((readMem {} ⟨none, 16769712⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word46 :=
  ((readMem {} ⟨none, 16769720⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word47 :=
  ((readMem {} ⟨none, 16769728⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word48 :=
  ((readMem {} ⟨none, 16769736⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word49 :=
  ((readMem {} ⟨none, 16769744⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word50 :=
  ((readMem {} ⟨none, 16769752⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word51 :=
  ((readMem {} ⟨none, 16769760⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word52 :=
  ((readMem {} ⟨none, 16769768⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word53 :=
  ((readMem {} ⟨none, 16769776⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word54 :=
  ((readMem {} ⟨none, 16769784⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word55 :=
  ((readMem {} ⟨none, 16769792⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word56 :=
  ((readMem {} ⟨none, 16769800⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word57 :=
  ((readMem {} ⟨none, 16769808⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word58 :=
  ((readMem {} ⟨none, 16769816⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word59 :=
  ((readMem {} ⟨none, 16769824⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word60 :=
  ((readMem {} ⟨none, 16769832⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word61 :=
  ((readMem {} ⟨none, 16769840⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word62 :=
  ((readMem {} ⟨none, 16769848⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word63 :=
  ((readMem {} ⟨none, 16769856⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word64 :=
  ((readMem {} ⟨none, 16769864⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word65 :=
  ((readMem {} ⟨none, 16769872⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word66 :=
  ((readMem {} ⟨none, 16769880⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word67 :=
  ((readMem {} ⟨none, 16769888⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word68 :=
  ((readMem {} ⟨none, 16769896⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word69 :=
  ((readMem {} ⟨none, 16769904⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word70 :=
  ((readMem {} ⟨none, 16769912⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word71 :=
  ((readMem {} ⟨none, 16769920⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word72 :=
  ((readMem {} ⟨none, 16769928⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word73 :=
  ((readMem {} ⟨none, 16769936⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word74 :=
  ((readMem {} ⟨none, 16769944⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word75 :=
  ((readMem {} ⟨none, 16769952⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word76 :=
  ((readMem {} ⟨none, 16769960⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word77 :=
  ((readMem {} ⟨none, 16769968⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word78 :=
  ((readMem {} ⟨none, 16769976⟩ frame.res.st.mem).getD (.c 0, [])).1

shrincs_expr word79 :=
  ((readMem {} ⟨none, 16769984⟩ frame.res.st.mem).getD (.c 0, [])).1

def frameExpr (i : Fin 80) : E :=
  match i.val with
  | 0 => word0.res
  | 1 => word1.res
  | 2 => word2.res
  | 3 => word3.res
  | 4 => word4.res
  | 5 => word5.res
  | 6 => word6.res
  | 7 => word7.res
  | 8 => word8.res
  | 9 => word9.res
  | 10 => word10.res
  | 11 => word11.res
  | 12 => word12.res
  | 13 => word13.res
  | 14 => word14.res
  | 15 => word15.res
  | 16 => word16.res
  | 17 => word17.res
  | 18 => word18.res
  | 19 => word19.res
  | 20 => word20.res
  | 21 => word21.res
  | 22 => word22.res
  | 23 => word23.res
  | 24 => word24.res
  | 25 => word25.res
  | 26 => word26.res
  | 27 => word27.res
  | 28 => word28.res
  | 29 => word29.res
  | 30 => word30.res
  | 31 => word31.res
  | 32 => word32.res
  | 33 => word33.res
  | 34 => word34.res
  | 35 => word35.res
  | 36 => word36.res
  | 37 => word37.res
  | 38 => word38.res
  | 39 => word39.res
  | 40 => word40.res
  | 41 => word41.res
  | 42 => word42.res
  | 43 => word43.res
  | 44 => word44.res
  | 45 => word45.res
  | 46 => word46.res
  | 47 => word47.res
  | 48 => word48.res
  | 49 => word49.res
  | 50 => word50.res
  | 51 => word51.res
  | 52 => word52.res
  | 53 => word53.res
  | 54 => word54.res
  | 55 => word55.res
  | 56 => word56.res
  | 57 => word57.res
  | 58 => word58.res
  | 59 => word59.res
  | 60 => word60.res
  | 61 => word61.res
  | 62 => word62.res
  | 63 => word63.res
  | 64 => word64.res
  | 65 => word65.res
  | 66 => word66.res
  | 67 => word67.res
  | 68 => word68.res
  | 69 => word69.res
  | 70 => word70.res
  | 71 => word71.res
  | 72 => word72.res
  | 73 => word73.res
  | 74 => word74.res
  | 75 => word75.res
  | 76 => word76.res
  | 77 => word77.res
  | 78 => word78.res
  | _ => word79.res

theorem frame_read (i : Fin 80) :
    readMem {} ⟨none, BitVec.ofNat 64 (16769352+8*i.val)⟩ frame.res.st.mem =
      some (frameExpr i, []) := by
  fin_cases i
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word0
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word1
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word2
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word3
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word4
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word5
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word6
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word7
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word8
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word9
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word10
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word11
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word12
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word13
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word14
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word15
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word16
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word17
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word18
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word19
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word20
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word21
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word22
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word23
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word24
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word25
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word26
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word27
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word28
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word29
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word30
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word31
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word32
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word33
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word34
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word35
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word36
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word37
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word38
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word39
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word40
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word41
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word42
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word43
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word44
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word45
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word46
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word47
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word48
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word49
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word50
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word51
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word52
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word53
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word54
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word55
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word56
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word57
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word58
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word59
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word60
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word61
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word62
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word63
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word64
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word65
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word66
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word67
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word68
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word69
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word70
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word71
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word72
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word73
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word74
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word75
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word76
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word77
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word78
  · exact congrArg (fun e => some (e, ([] : List Oblig))) word79

theorem frame_word_expr (s : MachineState) (i : Fin 80) :
    (frame.res.toState s).getMem (BitVec.ofNat 64 (16769352+8*i.val)) = (frameExpr i).eval s :=
  Result.toState_getMem_of_read frame.res s (frame_read i) (by simp [Oblig.all])

end ShrincsGolfCandidate.ShrincsKeygenCompressFrame
#print axioms ShrincsGolfCandidate.ShrincsKeygenCompressFrame.frame_word_expr
