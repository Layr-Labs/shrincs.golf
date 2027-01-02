import ShrincsGolfCandidate.CamusA156.Aggregate.Fast.PointBase
set_option maxHeartbeats 0
set_option maxRecDepth 29900
set_option Elab.async false
noncomputable section
namespace FastPoint.Factors


open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open A156.RowsClosed.Window A156.RowsClosed.WindowSound1
open A156.RowsClosed.WindowSound4 (Hit)
open ShrincsGolfCandidate.M_06c729b1d916a1af.AggregateRing
open ShrincsGolfCandidate.M_8a6cd662e3d1aaf5.AggregateBasis
open ShrincsGolfCandidate.M_8a6cd662e3d1aaf5.AggregateMoment
open ShrincsGolfCandidate.M_35c8e49272fde6d5
open ShrincsGolfCandidate.M_fbc3a77d81a3cdbe.AggregateOffers
open ShrincsGolfCandidate.M_ac7a6ce3c51b6faf.AggregateRatesBook
open ShrincsGolfCandidate.M_69c5c9e117fe512c.AggregateFlow (force force_eq invoiceQ lineAt k0 k1 peak exactAt)
open ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard
open ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateGuard
open ShrincsGolfCandidate.M_c41ab0cf0b334f31
open ShrincsGolfCandidate.M_9f3983791676cb13

-- Reversible math block. Expanded source SHA256 92eb25b4a65150ff532007e2a93d19962524f064b1501029846c6ee4c7e74e22
camus_math 96980 "s=WTR0k&j1vNZN3#P&qRD3a@$wF2fA%loQUxVzJ%N31.bE1;+wnd9Tm1i|,eRzYpJ2&=G;_Ls>.ttTVJger=&_4NF!_4OS0C]<1Xuz02Z3Sd#wC&6N4HeEl<x>DT*y;L?a4G[A|xz$3.Zg*.^tyjH.x>3Z7MlOHpx<_aBxwz%I486IowSD9udEPr!b[lh!FMixtK7inIkG%qA5;K92q$W<QSO1!C%X;RVC0X|;Qo?U&0W$*?Qas=)kr11R4y,^3^W,zvcpV^Mo|1p!&(wmhTbD6],ILtgrSplri!!7m(_![XXu79NVGBP!KuPr%p^.DKx^GY3BNUmyvW|Y=?y<_yqcJ$haC3tQ*!HJRM($_bQxSd58twRifQ1l4;ucd^t1CK0DT0R|box&PfFvngMk#G2;O6*#Kf*.TG]FC2:ft[(y7dAr?60T$kvt(#1NGwQP.S0?F.4Nhv(g5k6)7Gqg*I+VSYGP*^oY;S*U?EzG5,>Wa$($A@ot|vcoJz]v.>N]%[n(voVr[Qo=_cO?kfL_SI908><^pd6Y<2QW8[tRmSD+]&LhS(GRPHMZ|z%gH7KL7SApL$0OK!jk,eu,:SYYW<F#+6dG_rY9<xigLlxRod?gCyqBe5t%H_>kVkBG3:nQ3[TQ1=,+BNF7xtwZbg+hwv_ZS1U!He[co%Ksk4t%ojN^Y19@>UL2dNPno6t[S[oJ#+YOUl]CW)rS:()I!ZipQeNbRKz?Kv%hpo%:WzLY6>s#*7^+$Czk=0F,U@u)rVPfuZ%yoeWZ,P9e(]S*fCrE;P1aB*dq*(<:]y6&Xxle6J=gqe_#iM;%GB!71:f9v0LiUuOPd41nr^Hr+!)S@@U:ZFBvk*tYl[Cu#EyNpLBEh7q,BR<WS=8Dt#$e5Na%b9x0M8L_)@U7lE?)uv:q<b*]!UIq|g5(6bjsbfsPh.^Jupf*[sg!p|x]!*^Fpf5cth>1Ig]3X9zERBMkI]&kSYmHY](ifH0qso9^#5G7du;En<Uz9_+(+bi;YuQzf!x1Ug8^h|vVdUt_S>Mu%e%1X@eF<=:LGiW%(gP5EE9sk*?4sw$0,0IRP18PGb*NtFnioqSnGX8]fwVYdnrJK3lMD>uHOr9w[MomYSx_;2!7B)[86@Q]Df.iCeUN$L$tC_>Llt|0Txlm_+2#;=88Lp@soCPhe#rQb+ms+e,Hj5kXU)j^cOyjLA+aoK:ue:dJep.:unj2_#VOPy,!Qvq:Ld1p%w4ld<jXgk8aO8UHYA:t8idPq8gqC[uW+HIVyF^vmA1Yl(*Bn)Ba]iWBhPX:@$$(%]+%bptR<vPkCSCEv$>>nU8tPL>Bo,]Plf8#@+6ERWE<).i1weC(2idmX9Qr$6d^0:hd>t4M>nIq9?1zArp:D;K36&md|X0>=f5%_(YPnH!^VoUQp)wA7r6ZpRW:e<o@H]TL?vmQ2$__nsaWuVN_*=)=Rvnq+&X)=2qO)_AF=7Lk8!6x.B&;?hDKyyH$%D2hHPiYbLsK5)n7:t8J%JI!i3ksRr?DH=qIaaelt.!!D8G,,r.F]0Qu0@GNc[U71%a|wSxus<*dEHDtRCaYlYr@p0#bC>g*^M.=6_d;R1s%:mV|olZ=.iD3p[Dsa:GOM&AmCE[khf=$gya+6tYoE[khf=$gya+0e:1$&#f56I(]p<oJm^ljT%WE$7qCTHshyA]Axq>hrVTkrbt2@e<&.:rLlI9.&pxQ>MTlJV[j9#q<?TmS!QmSw[krh<dXWsCp&gTlF9^%w0]4vzN*Ba?9spAJA9S=b&%_*fW%YNIUTl?kVSaMJl;xCnMc=lrw>wsX(1pQt^+yQm@5?&SZjlf:Vmp3I1P5aZ@d<#bYvC5D578>vFKHX)ZoPKvw6yZ<Fcxl)y:T:g&IhJgGU[Smzy;+vk,apmtwqWs*>DN$<U!44CunsT;f.XP^n;;|t171q@f<VB^s$L#9KCscDkh+l+F66Y+D8;$R5bNZ[oK1N2!bQrSaO*OiJOKtHoCR!|hT8cE?M@w4rXoeyAS)uaf^0cMP25kGsoa4]nXGQ.!%n,M$5O,s2I.J871XlYmb0I?aLNPNbIY.Cw9@Yv2J:h)Oq,h>a%gB3&(@A76n8JDnxMKi;Fqz.,(r2<(dKdDk:>brxp4f2>;NL$48!Nfmnp>h*9&tUS5<7ZYi]%IyWIw&EM&%]QB&>sso+7B_m1qOJg,r6[$@e5sZ;S@COFWN,f(VC>f(PU)4D?R3V:<iyfqVfZ*&@Fodr%Hmd8WIE!3=([?90mZm!QT0q&VAngG|CN%:kP7UsQwk@iZ]tt$rdzFjlDd2,.NJ(6XYyL6$ttZe$|Vqt$q&L.tA<<)Hkv_DI.iYOgPO7HijvHjP(adE1(tx<._Tb8tx61Rlt?:%%og_$&39=nG+P^FIkuyP$8gM?_]BF@,p?cK[p#okLv5%S>J1F]gpX8qD*<_,M!RY709YPv?sw21?7Uo3B9xmQdZsi?g|&.isV%$Ut9#F_EfF>dkBte#Ivx8h&xQr[HaN8.CodxhDI&VTKRF4SRy4BltysW,wiVP4R5?P_DvE>8__l0iMWexU4>sNk[JQ_sZZ0|ScM+>YrUU?QrZMSG8UXvS|*.[>wLF4i8mq)QQVf4fpjmh*ck[[I06Wdd*Z4ooYM,y[3]LcGK<af1g&wbX>IMq57RUQL2vP<hNg)4a7MnHbK#Ut3QHMktaETtX4extcIvE:GTB;P?BuDl31l.^vHHm$GfcR@=R9A8O8c,D,u<O?9o=Q2E,L[InZOcvOkrAyc(QLSPL=R>TyFS+e.QMTFZvUb.)Iry3Y:#t;aY14o[q90P=)Tt%CcPA:l%X]79+zc@%+jU&j:%7ryoz0AK>t@^IpscL0^m@ewc+$3Q|Vy#stkE??@ri,Rz?t,I3FO(#*G?VHx;?^fvL;8b#RZ<%4$Ca&2EF5FuI$YOp^K!i!hsfg:kkQ*+DPZK,<FV4$4C%m@?qJk:;k@1gZ,tlo18h^34x;vbECLa%_opZjR7fcR%zcLg%@RhC$h3cXxy9(qQz9EhAllJwveNhG,PmVmh2%..s[s@Ft|PW:W@N[?E:^cebY%wB#jf@iO^pOR3RNAJY8@djkt#.u86DcNQKDGuy:AC8.,@zePfm[,t*#g:I>dk09+?9;gFX^U4YN<qmrD5fH6IM=.u&?%>G#n*5!q)W]bh;gKYNRrN9^lG[(g+I.T>5;LN#@4#*v49!5HOeB7F<3&VvDfOVZ[(uIYm?Z1*F9r#)%XwRx?gV=*j&kZc:V^=&VGwG[y<Zi9[@*Pt&eD[PzN?Y.5]57miV66%>QxlN>0XE_P.)XfuPjb]Og$bQupg:3GXIf76IJEjDPKP*5xG_c.3+i179^Xg>KAqnf1^Hg9i=w>U^L2:56hxbLnKc*S^Cc,ED8H:n=B]grk8YX17xBO(nz!T$$^4bIJY3,(&5I:n^+Ks1B+9lBH5[]zN$M_@ty#MaQBY5MUeMpRma!5RfY+^cHw]t_3J2a.,<&[P#NDMzqn8Y%r[swbk.>P=g%MrC.EnswjYAtA5]SWh;a.RN$o.jaWn*JpbVq5hD.bG4)c.h0Yby63MTvT]8nG*f1q@vR2sRAf0:P8ImC]anNW8l7(WpqF;NiuO+,rJ^bw.jzSMrAN&MX=E6+8.2Dfd9%3G8cAZUWfoa0w2H^+e_9fiI[nq!J:eoay2bi=sANAQl,P2IyvjRd@uL4TWK9Vi5s^nz&VZ(0Ir<Sewg8v44PZtE9+*%M|,@[@@+^^84bJr@wEd8>>n?OPiUt(L=R&CL[e==kax#4sRYV06CEb|j4Gf,NgOuybqw)(C#EWgz9#AB%8I>zXV,YW+c*p&<+1U>Ar#zWrt6GzIGO3r*+q?8mt,Ux5]Vgrd8]9|_fQeT6]XX14?1QWJdUZjj,$!f?0E_g&9Ya#_w3ox,9j8)p3iM&kxa$V.JJY|5X>Dqf60H]M&,&p4pc_R:@o|K5CRm$xt&a<%Ymp8crWsk0;3Wr,L^m#zCuA=Urh[e4+Osz#rQjcHyxxo:c!9Gf!xzJrj#WlmSw_1_,y;&NxMK(Di[sg]boC5HkNaOaEc,?P6e7XY#)wnM+qo+xyE)R+%#x%vQAX&ji)8.)iBGCINMV&(r:!>zVL0o#+!ENMYOk7j9@tZ)y$.C#E^Y7o|.|Zyu_Il^]VPt^8_,tnu0D9gp:%pU3!H>WguPjOyaFmem!%Pu(A*8l@BFDW&r7pS=:9g47aT<MR6Qy%&Y;^4BN8J!+l.V*cDUBRkX)^8cv7(D&d]9h1c3JlZ8!kl[.:ARU6dr6Mjo26=hm6&L#(Fe24I?UjRAJf8]FjBs06EwQj[ns0tnzJ|BJTb_PY!R7:d*rcu%mFL^!F1&Rw:?IA+ac7*!)|OQ,<.(O!(qvW;>C=NEBW]TY|Jc!(VmbbbfAp=dUxtNfMx=#RrkPMe!N=i@Tyks>yT0@7[OSZz:ttr^A@bo4GGrB&1k|^=gHQ7Ao4i9Z?M@PrkfFXuXRZV5c09Gun)e[=>@r#3o)#D8WWqkg$1e9<SRbYrO4r<z1ZwL5.70]@DG,_gZu%@9TyWc!60%:gM,L_Z)w>=HJ*.lpo!,fcKme)Wh)D_Wvey2zcyyEyi^MNOr^V:4%Ot*n=!w4P:VGePByBS&7ly5zztGi@U!Hif46IKllL+[2N&W^WIf73VaJj[tS0<i0edCNVc0Aj4nPX@hZh9Kbl>n>v=1c1WDg!Bk@1#A4g33LV3a[tDFXrfY(JL%57yFKqs]!OKI)z7*T7g+Yu>^hl5U70O1#2tC&9.7]m6PdLhJshik_#*GL%4A.gHlkimMnR8(&)#3:=m_KGtXS7R1g*F1A<%)LsDwu1)LCpW<1RT[&1PSy2Sn&axG7MH=,Uup(ZQiHqILVx<K8[d0gCOqPhqkuuO]h(HII3!,rx7t|w!KE*4o8RdU!#8%acZi)L?ASt?v*XZ%DXW:)F#y?|n33k9l)tmHm$tS!lclCq>Mh#0q@p!8#1H:t!5ffVoR3VbFHsn.lsU3ipx)GI*N;3SY@_6MB@*zG!,*lxK?AOjbpT[dPZCCz+ev)X7|rv4,3WQSkJaTy*%s)2wSL*t.X=AB*KOl52D3^:&qd5UlbYs0&#o4o%UnpH_P7dnXK^#3;c7DyReGF*eIw,6d8t7C+ay<q8FdO&_#6h[fIz0yb>+:KR^F3$QPtY|m6h)dC73]gCVyA;@tb@C]lSuav!v]:%8Y$y*G6K+*7FV1l0DJoK[SEeh^rYhR=s.ZK[KeK[u|8@!.frUjZ@uOq!s2(_$5J|c#nbmipXccTEnEx.23I+Vg||Z@k=SviVmQr^(>,<iQ5]+OAkUP*?rgT!5xhm_08FcnBr.8K1c#pAJID^x|<fZCp731P|!8Nf(whj?Y@w3Am0wChQSpXHWIC$D$&CM1RO;77.0=33360C9<].4J@]Vo9bVmYwLvyf04vr[8gUvdoRy|85PTV0Q;5=q2g3*SO.P+>6xPi46m4DkULFZ7*h]PlJ<(+<bP$,Vp7>k_y#oRIumn>,i.=Y!uqz[$N7d?yO!BL^jx4sz)J),s0WwP>cvb:3hY3_wZqRzt5=gNy>[3fPmBq)L8OcdAUhZ8yaAk066|mb:me;CNw!VU3_akp_:)4<RehkgdKQD]x!N2+TV9Y<X;B.l5>opkGhS57C^V(oF^OP?3JV2Y;^c^[t,|L.Z7wxSUN$V*PS^Qc#&41MB9;8Ob7gwg1Q,1#0Quh9EhmXZKQNY,W4qgIj&a,^Cu,54p(C)<fFAnt!B%>,wErvK9M@T*z8Gj6d?*a>,q6*i]&OCqy(#ES8#W?l0lMJF8%,vIfOIX:6O@nxOD&r$mhB,IMU+|>+D8eYLRMZjumV1sP=NN#B]YS,tY,wd4G7m<bCN2GtS+Y@21af%Oy)#@aJB.%,ek<6K?=!eY&V7?8o;QfsoIr#&:z(9SF$0I1#fMl?8N!)xw;JZPU2YI+aUbvLXkaWx7Na]b@+)A*eIcS4ftKdW<w<lk!:Vki92i$JWiht1B9jJsBQm^vAFYb.3j>$|7]rmVeO1Ud4:%6!&z|soFlCv2Ez9A!^qGoMaSzX]*kWI%lg=9XBT6YJE$6w5DdMfy&nXp;#Z^Vih6!eZj&$M[TVrD@.<idwlsm&$7@e9?5GDfuLyX+yxUOq4K%>oliS.mNAkVL83*GH=B8A|0%KS%C*9Y@x(Z|SBNZ^t7p.PlpFDAd=3vZ!1f$8%uUHGkF?jEiB@u7O#)4ReMf,+Smuq]IOL=dH,6u:_]_cUkxgAIpz<!)A^MSyoJ#8PC*Zga!a6StTs&XbKmW!@@1?sPA^&LW=vI8..?jAp%S33WLIe$C,X]qlKev(e(5RadG@T<](CLLno$OStTn^ibC_],7(D!Ebf+YG*ZIQ0^(#ATq|q_6bxK,7:#jBS_6I)|x[p5BO1pR57NPRl;Rs+>wf,u.ckV?1#&g.zC7%+T>$zACZPEc4#VL+v3jj]Za>(G!121OCdyhq:iXmd5Vv7_f(ZL9%UOOZCMPM$_hjOZEdy]7JYsR_cXF<N|#=4J(IMRwUz$]CAG=,[y]^!o%HKw>mrN_3*ngYw|M7|h^r=WDNl5f(%M9@ADdF9.:KYBUE(p$hO1ZjAl:GUTeI^8Jpgx1CY(&gD=.4+Ji3fL56@jWf|x=N38<+Ck5aAMKXrT_KOt;V6v8Ni[wYEfCj&>VBQZEgFUo9OCwcE|C7;=mKx@fIO0?UBTNE^37:$37JpH(oaiPF(YAb^aVkHpV4Qx$Fmv+pHNOnB5OmjOQce95d=gVxXuNw%JW5RQ#a+3gH6N5>yD9O$,LQ=Tao7BYc3O9OgW4rH65JM<.5<EV>a|L.!akYp1d6?guKGNA+.f0oT3i@&sFvSM7BT?uG+imos5*VLBZ)%_6OEJOfD<.<B&,K|v%g<vN&NP(#]sHMB2ByXy_4_ttsAEp?u2BFCjNNE*STC;nb=5c$D)M3OoDFRQL_y]EZGx<9&VWE5GejvoVc#fPaY!y[TwVg4YtT^1aed4V5fP?(#^raj6@O(<CrW?tG6429qDIKIEGEL2^LwkMl36;WGhc45Lq&3_Ojb!+(tZAN?_Z0|*GKww5G^yd,MJ^?WdO=AJooG,:I0:G>LfyK5auLEC?x:y[mQ4*(@U[wWL8&@;g;dwV%+4MVj$6sCHphQ5DWz?AnQ|&B7l%BWPA;h7>3oV!G@DwlT:y7LE|73_Cfm)IySE=$pz7+V&Vo1$b?:I_6irkO@nev*45P%,Egoa8<a=*71HZ@so]5sI!p:3,o1$(L4glsnpaU4v&xF8v5>SJ+%.pv!Kx0HcqBEBHlH@u)h5)p1:@rkZDBOmkIK;?>no0,EbtYdw^nD.oiLQk3vN,I6saDn#VDkOZ5SO3eTPs!T+(Kq(ik!+u@Ajf[+0e(WDJ(DZNI&wBqBT760Nw;mRue%JJ@l3h5hXs?rCeH>dhZFY61*jEnl@3?k98Z,#HNm_W(^p.K:P2DQug2evCMDU%FfMWTbphF5g[eF=,;CA:T8OjPCW<acM?%AqL.f5_z()h*dA0ZyFCrhqq+=_(JJORk]|yP,(e0xQiYAer>_kZ|5m#JX@3OF+zQs#sKT3o3q<JB=)20aF^!c+q:X4_6(5ic>[dU@2HZp>sc24:=V&yb7JSgWgP)35mPtkuC>FH*#kHl@J%BVm.s3B#bQn;<XaSqYv>f%3xIwN%O;dk:NwD5*LOD|x,Zb*&Fd9?:OjYlN4*jG*6I7;An#Xp$?DGxV,kb!2Yid_?$$:vq(IKp4lIb+]^goHCyW1cd+1mL5)+8escBY_SQiHXKI)rsJQ([cVTzvE?4y6+Za+!m#8FeD_*hueC.2CPF5h%aDzd^|v<OXor3Zp^k&rbCqB@k:@B+l3?%<HJnHaTs0iG7D=ck[ga%t|?bSOVL5P[yn!l<h$%WszXts5q7[Idp<bQ4O_J,I8hlBwzd&wTF3V*]*^tvn5tu*ov<5ql@*Ejl2ksvC4Tc+cu4nYI7J?HiF1soN)YrI$UcQx!K*@rI>eWPz@PO.7H9>KOoMcDQ?iFZwf.AsPWwuVwO9.6B%2oWIEENvs#b*ZqwAR<?3&8dB4@D9L#dq+yJCZ<[EP1y$.ZcKw5l!RwIm0k>j+JK!v$[!RgTbj2=ToK&!s5Pg%p;1<(WpQcd5K,AvfZO<N,qNYYvqj@KFE8J]d;fhO_4sC0olv!3CLdb.>)Tp_h7Ij3hh<RIf^m[_G=i#]&Wr#:$8IP5>p&^!K66CZNBMK&=P?,hSL0jdC.>mxGI|ux?4e.JlMIh<rlDXsn5HibNMT^C+@xm,]8wQ@#%Pk9LOUymm<R8+^!?tA:gBzYd01$nXtBy%;GqsURT]1i[EX9*MKC2de;]OP*jzhy;=^9Ptn[US0NAwPb=$J[Nt_^Hz43mEBUH%=s+GyqEK;Qx<MYbHrTX(##fBqQrZ!@jPEy7UH5;eL%WU<xovQA%]1k7A@bkdP&3rnPyG06[5&pN8<(P>xJ2_E.k;,6kU2FKBhl5.VMMlg.[p7LZ3wc]Jx1hp8aj_fWNm_ChbHz|bfMMM0n]O(:VrK4+Ial]5|tj+LkUG7!M8#z5.gc<cn^nnLJaRtBRGDFwC*9|fSh@%XnZ!vj5jfqd^#yX!l;wdjSab;2hV07)Q!Wqz54u^88V$E93praujgTWv?45zM&T0Z|zlpy_UE<8RXl^W(ztZIeElLUTGtWH@C.$SmQI_yuYILOztV*#Z3d&rEbo:?Yvkg=:+fM8y8%k0*Rq^Yzzh6D<O(P%.^eTd93vG0D&)_Q2NsnQ?lPJ!&+.#>?&2mCEjEiqDD<]lrlty2uGN,r*b,9&SLPK+8*6DHG5^owHaI|5>PgwvUo,z[qeSP;2XF,%ct+@;Iv4Kn&5fM|?k.iT_G]>;k,VdW3bmCulMm;qo5+5>366LDs+Pl_V&d+Ioc83fVyvTzwsuik_GU5C|(tn|d(9+NpkoW>pPNMJBND7Gykm#HL%JBK;;^_xDmFyoNap2@RmZhu,[mBjL?O>7L@5[J|r]+03gbsj9P$DugnUGs.RdrbD[pl_JJ.!]kOcR>)ITfF>XhU;$vc=jjeV<zr+D.m|d!LhMmv#t+im4r)qZTmcaEZKnp(WgM1p8JpLOBi7:#bX4VLYs<cfLPA()1dy2s7qt|NEt5.!S[1^UqlTM+Y3+oGRQ%NrvI5>x7^z@hk>)4U#mS?k>fajUzJ]lmRwM_CO4[4i[nmbGgVkR1QXbQLp&aln_E*vFZ4dMsI_M9TBETiWtHn[p*wKdF9?KLGyE==LQRJy4>VMZps|=c]xWd]:61|cc)H4=MXz5XET(S|URyThnrz9K+L1gF7ca5$6hQsm48f=<RdjCsUr7LMCQ)Y&9J[XYjz|N^AdlO[3p3%^*_!PVhef%qMeCj_5a:bZqh86Q,qIib(N,argfH)E%tq(%+;D=,u?7.gPj:E|Hg@X8&F<y3vyz#grpKeqpxIc?@JJtp&2ITY)BWeZ1#4S>+89=>DIXl]>s:ih2SjcWS8X!u$5dPRGiDJ4+[:j#fcjW!7[7uCJ9fy5CHDv?K=evuRTqAY>sRuy6*gbG$6zoLRQ9#eNvJXz+<D%]g+@(kg;Y.969[)iOO^u6Ibz;=7yn>p]^KR:lyT9oc8?0]uTkzpt^sHs2XAz[POiW2l(?QYB+ah7^DTx4Vd=B8Guo<;1,j0fD%EYLCTUri!!;)^#2%h:%>*y#Y5P;3mFZCh,:p)CBQ0Wzd5_x*_q1V)y+<H,D|^46()V3pt:oh+tR*omD^Kp_*>J;$4K+H4R0$ndp$(:VsI1AOt98L?W$yY^.Cg47D.hfX%Wc:fxx?ClFyw]iK#g(5sK_L[n3[b[hL_Tj_&NVe]k@I;ARiV7I8>kl6L^VvRk)&F5bfo+t?GK!5HnM_5Qmr=o]%$H?c(U84Tn::Ru.6Ma_PDnK4*KEgjo?kF:z_:c@&krkEjRA#12m=rlU1MY*%4zEhiovBUlSimiV<HFau9B9U<j_E^ui4U8(@qR,ax?Ze[Jx39q+&B0EQKE;ApKhWo3b6oiwa]+*PRt;6.|T_W0%eXc$=e9C?uSp:=qW70ET)j+&_RHO!aVIbLZ3&f*jEP%%6!#ZJz5!KQy@|1_srl8#ll|yks;&%L^TB0n3S|fWobV|pGw0X6M^u!=]0Md<kWVw&lnUj]QF$>M&c@L]%D6uz6XP0]98B>bmlwnMmt]+f*]e$@[+Xxm9vSqTNFYpkJZD_sF(U|#GL1>?z:leF0WmHIY@9r=4mIbQJ10s7HKURWI*UHfYCGQ.7!KEIN+*nB_K>+XmbETBUQF.z!]XW5u+C&$d>^zE*=V,pc#Z6+stjp$kvB2GI*)&ad9Lq]sjz,r#hz#+.3xd,b57mX^uA1BQieCAr2qtL>MkOetHc]K@uia6#*uhJQi3_+T8pYkP[xkg_[4fu_TcE?b7)YPRimjRJuA1B;S$PS.6y+7*G#A%6+i73xcpye>>XVjY7bI*b^tAzgc&VW*wD)yjey0tA?V!Rp@Y+LSP1<6:55ve6)Kg,]3hrXX8<nsqKasptuq4?82[??7v@7)HnK|T&4JR^VCxSF9G%$olo!:Y;eK2xAEz&uB7wXbKAvmVQxa>c>o14eyvjXOce;Kjr+NBgpANd)*^i^Lr@GjK]AO3j#l|)EtF),JiKUARmHF9%n0s...??ueAuzaMeEn=wl:nS(Qm6DzAv!zAXGA_+!c:nWpRE[k$^M0nJ)suXs<$<HWh_[v_l+K$xif5Neg#gT3q.1buZIuO9i,t[J$MCsbF<swZ+J)_Num&*tJ6oGj98FKX26[M#uMw@&n#gkVq5p2(mMGcGBS[)xdjszTB4X_W=ReUG!%Tf[!08e<Euw_<EW+3.2xUHtKPi!48:]i.RtHo]l&|N+36|Q6eZ7fwX>I!YWwXVY1BeR|i<Tb]O*c&YWoVH%tnPA!?EihED[#Xsa|bf*H_JR?_x[d!;dE0gJx7b4%bp[F8p6CmW(eCj?_(vi[pj>e6nON<5)76w*&y3Rn<TVw,mbBe0mN6Hx.)B?U4#fGEz7[?.*3iok3S5ZGrx&re)zwq2Db2(XBDPU3BqaT)HGA,LeyZk2Si+6=ZQ9P?GKQ=PWmcrXxG7j=mBYI?q&y?r,LG2H=mT.iX4dr6T9A?A7Rh3j1$Hlm|Eg2Fwd$d)+PP<BIDQ=vd#=($_3p)wy7k6G!XJY;mK6&^Dbjwtb(=*7cS7iLxRxV&SxQCsgZH0QVCb|Ll4NJ9N>sP[dCr6xLeiAqp_u[qf<MIxrm6Lr(A!<b,tkGus@0;AK?:Rv^7qYdEJ<q_p]^JmL^[9UmgzGb%.c*wy,hSn|@I@MxfMHKU;[Fd_H=.xuPu3rkTa=V]f#:pnv!XwRw:cokO6eorD_>w9!O]<iWS=n|H^x8WSi.CI#vU?^gdyu&Ldzg(o,d4Hp|kbw?^_*mrZ7dAa8O^z.V|PaoBMo3B>m*La2$9?x5]CR&^6SQg&,.+pzcp2(:O7F@&BtiDw;6=y?fi=<,C9TmG#R1Jjst+C8cfC[%Vel|zBt5N(1C37[<g8=3;G]vBzYIEzwClV66eF5w#9ThH5uNU]7s*MRIjbwxq^*#4|wEWnl0N>*8t_MBZcH@L;r8LTny<4k<!!!!!"


theorem oklastfalse0 :
    inspectAll (original .last) false 0 =
    inspectAll (selected tablelast) false 0 := by rfl
theorem oklastfalse1 :
    inspectAll (original .last) false 1 =
    inspectAll (selected tablelast) false 1 := by rfl
theorem oklastfalse2 :
    inspectAll (original .last) false 2 =
    inspectAll (selected tablelast) false 2 := by rfl
theorem oklastfalse3 :
    inspectAll (original .last) false 3 =
    inspectAll (selected tablelast) false 3 := by rfl
theorem oklastfalse4 :
    inspectAll (original .last) false 4 =
    inspectAll (selected tablelast) false 4 := by rfl
theorem oklastfalse5 :
    inspectAll (original .last) false 5 =
    inspectAll (selected tablelast) false 5 := by rfl
theorem oklastfalse6 :
    inspectAll (original .last) false 6 =
    inspectAll (selected tablelast) false 6 := by rfl
theorem oklasttrue0 :
    inspectAll (original .last) true 0 =
    inspectAll (selected tablelast) true 0 := by rfl
theorem oklasttrue1 :
    inspectAll (original .last) true 1 =
    inspectAll (selected tablelast) true 1 := by rfl
theorem oklasttrue2 :
    inspectAll (original .last) true 2 =
    inspectAll (selected tablelast) true 2 := by rfl
theorem oklasttrue3 :
    inspectAll (original .last) true 3 =
    inspectAll (selected tablelast) true 3 := by rfl
theorem oklasttrue4 :
    inspectAll (original .last) true 4 =
    inspectAll (selected tablelast) true 4 := by rfl
theorem oklasttrue5 :
    inspectAll (original .last) true 5 =
    inspectAll (selected tablelast) true 5 := by rfl
theorem oklasttrue6 :
    inspectAll (original .last) true 6 =
    inspectAll (selected tablelast) true 6 := by rfl
theorem inspectedlast (d : Bool) (s : Nat) (hs : s ≤ 6) :
    inspectAll (original .last) d s =
    inspectAll (selected tablelast) d s := by
  have h : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases d
  · exact oklastfalse0
  · exact oklasttrue0
  · exact oklastfalse1
  · exact oklasttrue1
  · exact oklastfalse2
  · exact oklasttrue2
  · exact oklastfalse3
  · exact oklasttrue3
  · exact oklastfalse4
  · exact oklasttrue4
  · exact oklastfalse5
  · exact oklasttrue5
  · exact oklastfalse6
  · exact oklasttrue6
end FastPoint.Factors
end
