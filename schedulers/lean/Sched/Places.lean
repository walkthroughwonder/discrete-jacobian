/-
  Sched/Places.lean -- data: a decision tree that finds the place of a rule in the list from its key.
  Written by code/gen_tree.py; checked in Sched/Distinct.lean.
-/
namespace Sched

inductive Tree where
  | leaf (n : Nat) : Tree
  | node (k : Nat) (l r : Tree) : Tree

def Tree.get : Tree → Nat → Nat
  | .leaf n, _ => n
  | .node k l r, x => bif Nat.blt x k then l.get x else r.get x

def tree00 : Tree :=
  (.node 2360549 (.node 2359515 (.node 36944 (.node 36928 (.node 36880 (.node 36867 (.leaf 1484) (.leaf 0)) (.node 36882 (.leaf 9) (.node 36883 (.leaf
  16) (.leaf 22)))) (.node 36936 (.node 36929 (.leaf 525) (.node 36931 (.leaf 1487) (.leaf 536))) (.node 36937 (.leaf 549) (.node 36939 (.leaf 554)
  (.leaf 561))))) (.node 2359328 (.node 36947 (.node 36945 (.leaf 573) (.node 36946 (.leaf 583) (.leaf 591))) (.node 2359296 (.leaf 597) (.node 2359301
  (.leaf 1466) (.leaf 1467)))) (.node 2359491 (.node 2359332 (.leaf 1468) (.node 2359333 (.leaf 1485) (.leaf 1486))) (.node 2359493 (.leaf 1) (.node
  2359512 (.leaf 2) (.leaf 3)))))) (.node 2360356 (.node 2359525 (.node 2359520 (.node 2359517 (.leaf 1469) (.leaf 4)) (.node 2359523 (.leaf 5) (.node
  2359524 (.leaf 6) (.leaf 7)))) (.node 2360341 (.node 2360336 (.leaf 8) (.node 2360338 (.leaf 10) (.leaf 1470))) (.node 2360352 (.leaf 11) (.node
  2360354 (.leaf 12) (.leaf 13))))) (.node 2360485 (.node 2360469 (.node 2360357 (.leaf 14) (.node 2360466 (.leaf 15) (.leaf 17))) (.node 2360482 (.leaf
  18) (.node 2360484 (.leaf 19) (.leaf 20)))) (.node 2360538 (.node 2360531 (.leaf 21) (.node 2360533 (.leaf 23) (.leaf 24))) (.node 2360541 (.leaf 25)
  (.node 2360547 (.leaf 26) (.leaf 27))))))) (.node 2363593 (.node 2363457 (.node 2363401 (.node 2363393 (.node 2363392 (.leaf 28) (.leaf 526)) (.node
  2363397 (.leaf 1471) (.node 2363400 (.leaf 527) (.leaf 528)))) (.node 2363425 (.node 2363405 (.leaf 529) (.node 2363424 (.leaf 530) (.leaf 531)))
  (.node 2363428 (.leaf 532) (.node 2363429 (.leaf 533) (.leaf 534))))) (.node 2363489 (.node 2363465 (.node 2363461 (.leaf 1472) (.node 2363464 (.leaf
  1473) (.leaf 535))) (.node 2363469 (.leaf 1474) (.node 2363488 (.leaf 1475) (.leaf 1476)))) (.node 2363587 (.node 2363492 (.leaf 1477) (.node 2363493
  (.leaf 1488) (.leaf 1489))) (.node 2363589 (.leaf 537) (.node 2363592 (.leaf 538) (.leaf 1478)))))) (.node 2363912 (.node 2363613 (.node 2363608
  (.node 2363595 (.leaf 539) (.node 2363597 (.leaf 540) (.leaf 541))) (.node 2363609 (.leaf 542) (.node 2363611 (.leaf 1479) (.leaf 543)))) (.node
  2363619 (.node 2363616 (.leaf 544) (.node 2363617 (.leaf 545) (.leaf 1480))) (.node 2363620 (.leaf 546) (.node 2363621 (.leaf 547) (.leaf 548)))))
  (.node 2363941 (.node 2363936 (.node 2363913 (.leaf 550) (.node 2363917 (.leaf 551) (.leaf 1481))) (.node 2363937 (.leaf 1482) (.node 2363940 (.leaf
  1483) (.leaf 552)))) (.node 2364000 (.node 2363977 (.leaf 553) (.node 2363981 (.leaf 555) (.leaf 556))) (.node 2364001 (.leaf 557) (.node 2364004
  (.leaf 558) (.leaf 559))))))))
def tree01 : Tree :=
  (.node 2621656 (.node 2364501 (.node 2364133 (.node 2364123 (.node 2364109 (.node 2364107 (.leaf 560) (.leaf 562)) (.node 2364120 (.leaf 563) (.node
  2364121 (.leaf 564) (.leaf 565)))) (.node 2364129 (.node 2364125 (.leaf 566) (.node 2364128 (.leaf 567) (.leaf 568))) (.node 2364131 (.leaf 569)
  (.node 2364132 (.leaf 570) (.leaf 571))))) (.node 2364449 (.node 2364434 (.node 2364432 (.leaf 572) (.node 2364433 (.leaf 574) (.leaf 575))) (.node
  2364437 (.leaf 576) (.node 2364448 (.leaf 577) (.leaf 578)))) (.node 2364453 (.node 2364450 (.leaf 579) (.node 2364452 (.leaf 580) (.leaf 581)))
  (.node 2364497 (.leaf 582) (.node 2364498 (.leaf 584) (.leaf 585)))))) (.node 2364634 (.node 2364565 (.node 2364516 (.node 2364513 (.leaf 586) (.node
  2364514 (.leaf 587) (.leaf 588))) (.node 2364517 (.leaf 589) (.node 2364562 (.leaf 590) (.leaf 592)))) (.node 2364581 (.node 2364578 (.leaf 593)
  (.node 2364580 (.leaf 594) (.leaf 595))) (.node 2364627 (.leaf 596) (.node 2364629 (.leaf 598) (.leaf 599))))) (.node 2621472 (.node 2364645 (.node
  2364637 (.leaf 600) (.node 2364643 (.leaf 601) (.leaf 602))) (.node 2621440 (.leaf 603) (.node 2621445 (.leaf 29) (.leaf 34)))) (.node 2621632 (.node
  2621476 (.leaf 44) (.node 2621477 (.leaf 52) (.leaf 58))) (.node 2621635 (.leaf 65) (.node 2621637 (.leaf 75) (.leaf 85))))))) (.node 2622656 (.node
  2622482 (.node 2621668 (.node 2621661 (.node 2621659 (.leaf 101) (.leaf 109)) (.node 2621664 (.leaf 116) (.node 2621667 (.leaf 128) (.leaf 138))))
  (.node 2622466 (.node 2621669 (.leaf 146) (.node 2622464 (.leaf 152) (.leaf 159))) (.node 2622469 (.leaf 169) (.node 2622480 (.leaf 179) (.leaf
  195))))) (.node 2622592 (.node 2622498 (.node 2622485 (.leaf 203) (.node 2622496 (.leaf 210) (.leaf 222))) (.node 2622500 (.leaf 232) (.node 2622501
  (.leaf 240) (.leaf 246)))) (.node 2622624 (.node 2622594 (.leaf 253) (.node 2622597 (.leaf 263) (.leaf 272))) (.node 2622628 (.leaf 286) (.node
  2622629 (.leaf 296) (.leaf 302)))))) (.node 2622688 (.node 2622675 (.node 2622661 (.node 2622658 (.leaf 309) (.node 2622659 (.leaf 326) (.leaf 343)))
  (.node 2622672 (.leaf 359) (.node 2622674 (.leaf 383) (.leaf 397)))) (.node 2622682 (.node 2622677 (.leaf 410) (.node 2622680 (.leaf 422) (.leaf
  441))) (.node 2622683 (.leaf 451) (.node 2622685 (.leaf 460) (.leaf 468))))) (.node 2625601 (.node 2622692 (.node 2622690 (.leaf 482) (.node 2622691
  (.leaf 494) (.leaf 504))) (.node 2622693 (.leaf 512) (.node 2625600 (.leaf 518) (.leaf 604)))) (.node 2625609 (.node 2625605 (.leaf 615) (.node
  2625608 (.leaf 624) (.leaf 640))) (.node 2625613 (.leaf 648) (.node 2625632 (.leaf 655) (.leaf 667))))))))
def tree02 : Tree :=
  (.node 2626661 (.node 2626245 (.node 2625761 (.node 2625733 (.node 2625637 (.node 2625636 (.leaf 677) (.leaf 685)) (.node 2625728 (.leaf 691) (.node
  2625729 (.leaf 698) (.leaf 710)))) (.node 2625739 (.node 2625736 (.leaf 726) (.node 2625737 (.leaf 743) (.leaf 757))) (.node 2625741 (.leaf 769)
  (.node 2625760 (.leaf 779) (.leaf 795))))) (.node 2626080 (.node 2626048 (.node 2625764 (.leaf 805) (.node 2625765 (.leaf 815) (.leaf 821))) (.node
  2626049 (.leaf 828) (.node 2626053 (.leaf 839) (.leaf 847)))) (.node 2626240 (.node 2626084 (.leaf 861) (.node 2626085 (.leaf 871) (.leaf 877)))
  (.node 2626241 (.leaf 884) (.node 2626243 (.leaf 902) (.leaf 918)))))) (.node 2626276 (.node 2626265 (.node 2626251 (.node 2626248 (.leaf 934) (.node
  2626249 (.leaf 958) (.leaf 972))) (.node 2626253 (.leaf 985) (.node 2626264 (.leaf 997) (.leaf 1016)))) (.node 2626272 (.node 2626267 (.leaf 1026)
  (.node 2626269 (.leaf 1035) (.leaf 1043))) (.node 2626273 (.leaf 1057) (.node 2626275 (.leaf 1069) (.leaf 1079))))) (.node 2626632 (.node 2626625
  (.node 2626277 (.leaf 1087) (.node 2626624 (.leaf 1093) (.leaf 1100))) (.node 2626626 (.leaf 1118) (.node 2626629 (.leaf 1133) (.leaf 1147)))) (.node
  2626656 (.node 2626633 (.leaf 1168) (.node 2626637 (.leaf 1178) (.leaf 1185))) (.node 2626657 (.leaf 1197) (.node 2626660 (.leaf 1209) (.leaf
  1217))))))) (.node 167772525 (.node 2626784 (.node 2626757 (.node 2626753 (.node 2626752 (.leaf 1223) (.leaf 1230)) (.node 2626754 (.leaf 1257) (.node
  2626755 (.leaf 1281) (.leaf 1304)))) (.node 2626762 (.node 2626760 (.leaf 1325) (.node 2626761 (.leaf 1355) (.leaf 1372))) (.node 2626763 (.leaf 1387)
  (.node 2626765 (.leaf 1400) (.leaf 1411))))) (.node 167772208 (.node 2626789 (.node 2626785 (.leaf 1429) (.node 2626788 (.leaf 1443) (.leaf 1453)))
  (.node 167772160 (.leaf 1459) (.node 167772167 (.leaf 1490) (.leaf 30)))) (.node 167772485 (.node 167772214 (.leaf 31) (.node 167772215 (.leaf 32)
  (.leaf 33))) (.node 167772487 (.leaf 35) (.node 167772520 (.leaf 36) (.leaf 37)))))) (.node 167774263 (.node 167774240 (.node 167772533 (.node
  167772527 (.leaf 38) (.node 167772528 (.leaf 39) (.leaf 40))) (.node 167772534 (.leaf 41) (.node 167772535 (.leaf 42) (.leaf 43)))) (.node 167774256
  (.node 167774244 (.leaf 45) (.node 167774247 (.leaf 46) (.leaf 47))) (.node 167774260 (.leaf 48) (.node 167774262 (.leaf 49) (.leaf 50))))) (.node
  167774565 (.node 167774516 (.node 167774500 (.leaf 51) (.node 167774503 (.leaf 53) (.leaf 54))) (.node 167774518 (.leaf 55) (.node 167774519 (.leaf
  56) (.leaf 57)))) (.node 167774575 (.node 167774567 (.leaf 59) (.node 167774572 (.leaf 60) (.leaf 61))) (.node 167774581 (.leaf 62) (.node 167774583
  (.leaf 63) (.leaf 64))))))))
def tree03 : Tree :=
  (.node 167786333 (.node 167784797 (.node 167784647 (.node 167784479 (.node 167784455 (.node 167784451 (.leaf 66) (.leaf 1491)) (.node 167784472 (.leaf
  67) (.node 167784475 (.leaf 68) (.leaf 69)))) (.node 167784502 (.node 167784496 (.leaf 70) (.node 167784499 (.leaf 71) (.leaf 72))) (.node 167784503
  (.leaf 73) (.node 167784643 (.leaf 74) (.leaf 76))))) (.node 167784694 (.node 167784671 (.node 167784664 (.leaf 77) (.node 167784667 (.leaf 78) (.leaf
  79))) (.node 167784688 (.leaf 80) (.node 167784691 (.leaf 81) (.leaf 82)))) (.node 167784775 (.node 167784695 (.leaf 83) (.node 167784773 (.leaf 84)
  (.leaf 86))) (.node 167784792 (.leaf 87) (.node 167784795 (.leaf 88) (.leaf 89)))))) (.node 167786011 (.node 167784816 (.node 167784811 (.node
  167784799 (.leaf 90) (.node 167784808 (.leaf 91) (.leaf 92))) (.node 167784813 (.leaf 93) (.node 167784815 (.leaf 94) (.leaf 95)))) (.node 167784822
  (.node 167784819 (.leaf 96) (.node 167784821 (.leaf 97) (.leaf 98))) (.node 167784823 (.leaf 99) (.node 167786008 (.leaf 100) (.leaf 102))))) (.node
  167786203 (.node 167786035 (.node 167786015 (.leaf 103) (.node 167786032 (.leaf 104) (.leaf 105))) (.node 167786038 (.leaf 106) (.node 167786039
  (.leaf 107) (.leaf 108)))) (.node 167786227 (.node 167786207 (.leaf 110) (.node 167786224 (.leaf 111) (.leaf 112))) (.node 167786230 (.leaf 113)
  (.node 167786231 (.leaf 114) (.leaf 115))))))) (.node 167786739 (.node 167786528 (.node 167786351 (.node 167786344 (.node 167786335 (.leaf 117) (.leaf
  118)) (.node 167786347 (.leaf 119) (.node 167786349 (.leaf 120) (.leaf 121)))) (.node 167786357 (.node 167786352 (.leaf 122) (.node 167786355 (.leaf
  123) (.leaf 124))) (.node 167786358 (.leaf 125) (.node 167786359 (.leaf 126) (.leaf 127))))) (.node 167786548 (.node 167786535 (.node 167786531 (.leaf
  129) (.node 167786532 (.leaf 130) (.leaf 131))) (.node 167786544 (.leaf 132) (.node 167786547 (.leaf 133) (.leaf 134)))) (.node 167786723 (.node
  167786550 (.leaf 135) (.node 167786551 (.leaf 136) (.leaf 137))) (.node 167786724 (.leaf 139) (.node 167786727 (.leaf 140) (.leaf 141)))))) (.node
  167786863 (.node 167786804 (.node 167786743 (.node 167786740 (.leaf 142) (.node 167786742 (.leaf 143) (.leaf 144))) (.node 167786788 (.leaf 145)
  (.node 167786791 (.leaf 147) (.leaf 148)))) (.node 167786853 (.node 167786806 (.leaf 149) (.node 167786807 (.leaf 150) (.leaf 151))) (.node 167786855
  (.leaf 153) (.node 167786860 (.leaf 154) (.leaf 155))))) (.node 167837712 (.node 167837696 (.node 167786869 (.leaf 156) (.node 167786871 (.leaf 157)
  (.leaf 158))) (.node 167837698 (.leaf 160) (.node 167837703 (.leaf 161) (.leaf 162)))) (.node 167837744 (.node 167837714 (.leaf 1492) (.node 167837719
  (.leaf 163) (.leaf 164))) (.node 167837746 (.leaf 165) (.node 167837750 (.leaf 166) (.leaf 167))))))))
def tree04 : Tree :=
  (.node 167839093 (.node 167838070 (.node 167838023 (.node 167837847 (.node 167837831 (.node 167837826 (.leaf 168) (.leaf 170)) (.node 167837840 (.leaf
  171) (.node 167837842 (.leaf 172) (.leaf 173)))) (.node 167837878 (.node 167837872 (.leaf 174) (.node 167837874 (.leaf 175) (.leaf 176))) (.node
  167837879 (.leaf 177) (.node 167838021 (.leaf 178) (.leaf 180))))) (.node 167838058 (.node 167838037 (.node 167838032 (.leaf 181) (.node 167838034
  (.leaf 182) (.leaf 183))) (.node 167838039 (.leaf 184) (.node 167838056 (.leaf 185) (.leaf 186)))) (.node 167838064 (.node 167838061 (.leaf 187)
  (.node 167838063 (.leaf 188) (.leaf 189))) (.node 167838066 (.leaf 190) (.node 167838069 (.leaf 191) (.leaf 192)))))) (.node 167838896 (.node
  167838768 (.node 167838736 (.node 167838071 (.leaf 193) (.leaf 194)) (.node 167838738 (.leaf 196) (.node 167838743 (.leaf 197) (.leaf 198)))) (.node
  167838775 (.node 167838770 (.leaf 199) (.node 167838774 (.leaf 200) (.leaf 201))) (.node 167838866 (.leaf 202) (.node 167838871 (.leaf 204) (.leaf
  205))))) (.node 167839080 (.node 167838903 (.node 167838898 (.leaf 206) (.node 167838902 (.leaf 207) (.leaf 208))) (.node 167839061 (.leaf 209) (.node
  167839063 (.leaf 211) (.leaf 212)))) (.node 167839087 (.node 167839082 (.leaf 213) (.node 167839085 (.leaf 214) (.leaf 215))) (.node 167839088 (.leaf
  216) (.node 167839090 (.leaf 217) (.leaf 218))))))) (.node 167840055 (.node 167839799 (.node 167839780 (.node 167839095 (.node 167839094 (.leaf 219)
  (.leaf 220)) (.node 167839776 (.leaf 221) (.node 167839778 (.leaf 223) (.leaf 224)))) (.node 167839794 (.node 167839783 (.leaf 225) (.node 167839792
  (.leaf 226) (.leaf 227))) (.node 167839796 (.leaf 228) (.node 167839798 (.leaf 229) (.leaf 230))))) (.node 167839926 (.node 167839911 (.node 167839906
  (.leaf 231) (.node 167839908 (.leaf 233) (.leaf 234))) (.node 167839922 (.leaf 235) (.node 167839924 (.leaf 236) (.leaf 237)))) (.node 167840039
  (.node 167839927 (.leaf 238) (.node 167840036 (.leaf 239) (.leaf 241))) (.node 167840052 (.leaf 242) (.node 167840054 (.leaf 243) (.leaf 244))))))
  (.node 167845911 (.node 167840119 (.node 167840108 (.node 167840101 (.leaf 245) (.node 167840103 (.leaf 247) (.leaf 248))) (.node 167840111 (.leaf
  249) (.node 167840117 (.leaf 250) (.leaf 251)))) (.node 167845895 (.node 167845888 (.leaf 252) (.node 167845890 (.leaf 254) (.leaf 255))) (.node
  167845904 (.leaf 256) (.node 167845906 (.leaf 257) (.leaf 1493))))) (.node 167846023 (.node 167845942 (.node 167845936 (.leaf 258) (.node 167845938
  (.leaf 259) (.leaf 260))) (.node 167845943 (.leaf 261) (.node 167846018 (.leaf 262) (.leaf 264)))) (.node 167846064 (.node 167846032 (.leaf 265)
  (.node 167846039 (.leaf 266) (.leaf 267))) (.node 167846066 (.leaf 268) (.node 167846070 (.leaf 269) (.leaf 270))))))))
def tree05 : Tree :=
  (.node 167850034 (.node 167848228 (.node 167846261 (.node 167846248 (.node 167846215 (.node 167846213 (.leaf 271) (.leaf 273)) (.node 167846229 (.leaf
  274) (.node 167846231 (.leaf 275) (.leaf 276)))) (.node 167846255 (.node 167846250 (.leaf 277) (.node 167846253 (.leaf 278) (.leaf 279))) (.node
  167846256 (.leaf 280) (.node 167846258 (.leaf 281) (.leaf 282))))) (.node 167847975 (.node 167847968 (.node 167846262 (.leaf 283) (.node 167846263
  (.leaf 284) (.leaf 285))) (.node 167847970 (.leaf 287) (.node 167847972 (.leaf 288) (.leaf 289)))) (.node 167847988 (.node 167847984 (.leaf 290)
  (.node 167847986 (.leaf 291) (.leaf 292))) (.node 167847990 (.leaf 293) (.node 167847991 (.leaf 294) (.leaf 295)))))) (.node 167849986 (.node
  167848295 (.node 167848246 (.node 167848231 (.leaf 297) (.node 167848244 (.leaf 298) (.leaf 299))) (.node 167848247 (.leaf 300) (.node 167848293
  (.leaf 301) (.leaf 303)))) (.node 167848309 (.node 167848300 (.leaf 304) (.node 167848303 (.leaf 305) (.leaf 306))) (.node 167848311 (.leaf 307)
  (.node 167849984 (.leaf 308) (.leaf 310))))) (.node 167850007 (.node 167850000 (.node 167849987 (.leaf 311) (.node 167849991 (.leaf 312) (.leaf 313)))
  (.node 167850002 (.leaf 314) (.node 167850003 (.leaf 315) (.leaf 1494)))) (.node 167850011 (.node 167850008 (.leaf 316) (.node 167850010 (.leaf 317)
  (.leaf 318))) (.node 167850015 (.leaf 319) (.node 167850032 (.leaf 320) (.leaf 321))))))) (.node 167850194 (.node 167850136 (.node 167850115 (.node
  167850038 (.node 167850035 (.leaf 322) (.leaf 323)) (.node 167850039 (.leaf 324) (.node 167850114 (.leaf 325) (.leaf 327)))) (.node 167850130 (.node
  167850119 (.leaf 328) (.node 167850128 (.leaf 329) (.leaf 330))) (.node 167850131 (.leaf 331) (.node 167850135 (.leaf 332) (.leaf 333))))) (.node
  167850163 (.node 167850143 (.node 167850138 (.leaf 334) (.node 167850139 (.leaf 335) (.leaf 336))) (.node 167850160 (.leaf 337) (.node 167850162
  (.leaf 338) (.leaf 339)))) (.node 167850179 (.node 167850166 (.leaf 340) (.node 167850167 (.leaf 341) (.leaf 342))) (.node 167850183 (.leaf 344)
  (.node 167850192 (.leaf 345) (.leaf 346)))))) (.node 167850309 (.node 167850207 (.node 167850200 (.node 167850195 (.leaf 347) (.node 167850199 (.leaf
  348) (.leaf 349))) (.node 167850202 (.leaf 350) (.node 167850203 (.leaf 351) (.leaf 352)))) (.node 167850227 (.node 167850224 (.leaf 353) (.node
  167850226 (.leaf 354) (.leaf 355))) (.node 167850230 (.leaf 356) (.node 167850231 (.leaf 357) (.leaf 358))))) (.node 167850327 (.node 167850322 (.node
  167850311 (.leaf 360) (.node 167850320 (.leaf 361) (.leaf 362))) (.node 167850323 (.leaf 363) (.node 167850325 (.leaf 364) (.leaf 365)))) (.node
  167850331 (.node 167850328 (.leaf 366) (.node 167850330 (.leaf 367) (.leaf 368))) (.node 167850333 (.leaf 369) (.node 167850335 (.leaf 370) (.leaf
  371))))))))
def tree06 : Tree :=
  (.node 167851349 (.node 167851063 (.node 167851024 (.node 167850352 (.node 167850347 (.node 167850346 (.leaf 372) (.leaf 373)) (.node 167850349 (.leaf
  374) (.node 167850351 (.leaf 375) (.leaf 376)))) (.node 167850357 (.node 167850354 (.leaf 377) (.node 167850355 (.leaf 378) (.leaf 379))) (.node
  167850358 (.leaf 380) (.node 167850359 (.leaf 381) (.leaf 382))))) (.node 167851035 (.node 167851031 (.node 167851026 (.leaf 384) (.node 167851027
  (.leaf 385) (.leaf 386))) (.node 167851032 (.leaf 387) (.node 167851034 (.leaf 388) (.leaf 389)))) (.node 167851058 (.node 167851039 (.leaf 390)
  (.node 167851056 (.leaf 391) (.leaf 392))) (.node 167851059 (.leaf 393) (.node 167851062 (.leaf 394) (.leaf 395)))))) (.node 167851191 (.node
  167851163 (.node 167851159 (.node 167851154 (.leaf 396) (.node 167851155 (.leaf 398) (.leaf 399))) (.node 167851160 (.leaf 400) (.node 167851162
  (.leaf 401) (.leaf 402)))) (.node 167851186 (.node 167851167 (.leaf 403) (.node 167851184 (.leaf 404) (.leaf 405))) (.node 167851187 (.leaf 406)
  (.node 167851190 (.leaf 407) (.leaf 408))))) (.node 167851231 (.node 167851224 (.node 167851219 (.leaf 409) (.node 167851223 (.leaf 411) (.leaf 412)))
  (.node 167851226 (.leaf 413) (.node 167851227 (.leaf 414) (.leaf 415)))) (.node 167851251 (.node 167851248 (.leaf 416) (.node 167851250 (.leaf 417)
  (.leaf 418))) (.node 167851254 (.leaf 419) (.node 167851255 (.leaf 420) (.leaf 421))))))) (.node 167851570 (.node 167851375 (.node 167851357 (.node
  167851352 (.node 167851351 (.leaf 423) (.leaf 424)) (.node 167851354 (.leaf 425) (.node 167851355 (.leaf 426) (.leaf 427)))) (.node 167851370 (.node
  167851359 (.leaf 428) (.node 167851368 (.leaf 429) (.leaf 430))) (.node 167851371 (.leaf 431) (.node 167851373 (.leaf 432) (.leaf 433))))) (.node
  167851383 (.node 167851379 (.node 167851376 (.leaf 434) (.node 167851378 (.leaf 435) (.leaf 436))) (.node 167851381 (.leaf 437) (.node 167851382
  (.leaf 438) (.leaf 439)))) (.node 167851547 (.node 167851544 (.leaf 440) (.node 167851546 (.leaf 442) (.leaf 443))) (.node 167851551 (.leaf 444)
  (.node 167851568 (.leaf 445) (.leaf 446)))))) (.node 167851739 (.node 167851679 (.node 167851575 (.node 167851571 (.leaf 447) (.node 167851574 (.leaf
  448) (.leaf 449))) (.node 167851674 (.leaf 450) (.node 167851675 (.leaf 452) (.leaf 453)))) (.node 167851699 (.node 167851696 (.leaf 454) (.node
  167851698 (.leaf 455) (.leaf 456))) (.node 167851702 (.leaf 457) (.node 167851703 (.leaf 458) (.leaf 459))))) (.node 167851767 (.node 167851762 (.node
  167851743 (.leaf 461) (.node 167851760 (.leaf 462) (.leaf 463))) (.node 167851763 (.leaf 464) (.node 167851766 (.leaf 465) (.leaf 466)))) (.node
  167851880 (.node 167851869 (.leaf 467) (.node 167851871 (.leaf 469) (.leaf 470))) (.node 167851882 (.leaf 471) (.node 167851883 (.leaf 472) (.leaf
  473))))))))
def tree07 : Tree :=
  (.node 168038401 (.node 167852210 (.node 167852068 (.node 167851893 (.node 167851888 (.node 167851887 (.leaf 474) (.leaf 475)) (.node 167851890 (.leaf
  476) (.node 167851891 (.leaf 477) (.leaf 478)))) (.node 167852064 (.node 167851894 (.leaf 479) (.node 167851895 (.leaf 480) (.leaf 481))) (.node
  167852066 (.leaf 483) (.node 167852067 (.leaf 484) (.leaf 485))))) (.node 167852086 (.node 167852082 (.node 167852071 (.leaf 486) (.node 167852080
  (.leaf 487) (.leaf 488))) (.node 167852083 (.leaf 489) (.node 167852084 (.leaf 490) (.leaf 491)))) (.node 167852195 (.node 167852087 (.leaf 492)
  (.node 167852194 (.leaf 493) (.leaf 495))) (.node 167852196 (.leaf 496) (.node 167852199 (.leaf 497) (.leaf 498)))))) (.node 167852324 (.node
  167852260 (.node 167852214 (.node 167852211 (.leaf 499) (.node 167852212 (.leaf 500) (.leaf 501))) (.node 167852215 (.leaf 502) (.node 167852259
  (.leaf 503) (.leaf 505)))) (.node 167852276 (.node 167852263 (.leaf 506) (.node 167852275 (.leaf 507) (.leaf 508))) (.node 167852278 (.leaf 509)
  (.node 167852279 (.leaf 510) (.leaf 511))))) (.node 167852391 (.node 167852342 (.node 167852327 (.leaf 513) (.node 167852340 (.leaf 514) (.leaf 515)))
  (.node 167852343 (.leaf 516) (.node 167852389 (.leaf 517) (.leaf 519)))) (.node 167852405 (.node 167852396 (.leaf 520) (.node 167852399 (.leaf 521)
  (.leaf 522))) (.node 167852407 (.leaf 523) (.node 168038400 (.leaf 524) (.leaf 605))))))) (.node 168038735 (.node 168038472 (.node 168038448 (.node
  168038408 (.node 168038407 (.leaf 606) (.leaf 607)) (.node 168038409 (.leaf 608) (.node 168038415 (.leaf 609) (.leaf 610)))) (.node 168038455 (.node
  168038449 (.leaf 611) (.node 168038454 (.leaf 612) (.leaf 613))) (.node 168038465 (.leaf 614) (.node 168038471 (.leaf 1495) (.leaf 616))))) (.node
  168038519 (.node 168038512 (.node 168038473 (.leaf 617) (.node 168038479 (.leaf 618) (.leaf 619))) (.node 168038513 (.leaf 620) (.node 168038518
  (.leaf 621) (.leaf 622)))) (.node 168038728 (.node 168038725 (.leaf 623) (.node 168038727 (.leaf 625) (.leaf 626))) (.node 168038729 (.leaf 627)
  (.node 168038733 (.leaf 628) (.leaf 629)))))) (.node 168038927 (.node 168038769 (.node 168038765 (.node 168038760 (.leaf 630) (.node 168038761 (.leaf
  631) (.leaf 632))) (.node 168038767 (.leaf 633) (.node 168038768 (.leaf 634) (.leaf 635)))) (.node 168038775 (.node 168038773 (.leaf 636) (.node
  168038774 (.leaf 637) (.leaf 638))) (.node 168038920 (.leaf 639) (.node 168038921 (.leaf 641) (.leaf 642))))) (.node 168038991 (.node 168038966 (.node
  168038960 (.leaf 643) (.node 168038961 (.leaf 644) (.leaf 645))) (.node 168038967 (.leaf 646) (.node 168038985 (.leaf 647) (.leaf 649)))) (.node
  168039030 (.node 168039024 (.leaf 650) (.node 168039025 (.leaf 651) (.leaf 652))) (.node 168039031 (.leaf 653) (.node 168039245 (.leaf 654) (.leaf
  656))))))))
def tree08 : Tree :=
  (.node 168046646 (.node 168040564 (.node 168040481 (.node 168039280 (.node 168039273 (.node 168039272 (.leaf 657) (.leaf 658)) (.node 168039277 (.leaf
  659) (.node 168039279 (.leaf 660) (.leaf 661)))) (.node 168039286 (.node 168039281 (.leaf 662) (.node 168039285 (.leaf 663) (.leaf 664))) (.node
  168039287 (.leaf 665) (.node 168040480 (.leaf 666) (.leaf 668))))) (.node 168040502 (.node 168040496 (.node 168040484 (.leaf 669) (.node 168040487
  (.leaf 670) (.leaf 671))) (.node 168040497 (.leaf 672) (.node 168040500 (.leaf 673) (.leaf 674)))) (.node 168040548 (.node 168040503 (.leaf 675)
  (.node 168040545 (.leaf 676) (.leaf 678))) (.node 168040551 (.leaf 679) (.node 168040561 (.leaf 680) (.leaf 681)))))) (.node 168040815 (.node
  168040756 (.node 168040567 (.node 168040566 (.leaf 682) (.leaf 683)) (.node 168040740 (.leaf 684) (.node 168040743 (.leaf 686) (.leaf 687)))) (.node
  168040805 (.node 168040758 (.leaf 688) (.node 168040759 (.leaf 689) (.leaf 690))) (.node 168040807 (.leaf 692) (.node 168040812 (.leaf 693) (.leaf
  694))))) (.node 168046600 (.node 168046592 (.node 168040821 (.leaf 695) (.node 168040823 (.leaf 696) (.leaf 697))) (.node 168046593 (.leaf 699) (.node
  168046599 (.leaf 700) (.leaf 701)))) (.node 168046607 (.node 168046601 (.leaf 702) (.node 168046603 (.leaf 703) (.leaf 704))) (.node 168046640 (.leaf
  705) (.node 168046641 (.leaf 706) (.leaf 707))))))) (.node 168046925 (.node 168046683 (.node 168046664 (.node 168046657 (.node 168046647 (.leaf 708)
  (.leaf 709)) (.node 168046659 (.leaf 711) (.node 168046663 (.leaf 1496) (.leaf 712)))) (.node 168046671 (.node 168046665 (.leaf 713) (.node 168046667
  (.leaf 714) (.leaf 715))) (.node 168046680 (.leaf 716) (.node 168046681 (.leaf 717) (.leaf 718))))) (.node 168046711 (.node 168046705 (.node 168046687
  (.leaf 719) (.node 168046704 (.leaf 720) (.leaf 721))) (.node 168046707 (.leaf 722) (.node 168046710 (.leaf 723) (.leaf 724)))) (.node 168046920
  (.node 168046917 (.leaf 725) (.node 168046919 (.leaf 727) (.leaf 728))) (.node 168046921 (.leaf 729) (.node 168046923 (.leaf 730) (.leaf 731))))))
  (.node 168047113 (.node 168046960 (.node 168046953 (.node 168046927 (.leaf 732) (.node 168046952 (.leaf 733) (.leaf 734))) (.node 168046957 (.leaf
  735) (.node 168046959 (.leaf 736) (.leaf 737)))) (.node 168046966 (.node 168046961 (.leaf 738) (.node 168046965 (.leaf 739) (.leaf 740))) (.node
  168046967 (.leaf 741) (.node 168047112 (.leaf 742) (.leaf 744))))) (.node 168047135 (.node 168047128 (.node 168047115 (.leaf 745) (.node 168047119
  (.leaf 746) (.leaf 747))) (.node 168047129 (.leaf 748) (.node 168047131 (.leaf 749) (.leaf 750)))) (.node 168047155 (.node 168047152 (.leaf 751)
  (.node 168047153 (.leaf 752) (.leaf 753))) (.node 168047158 (.leaf 754) (.node 168047159 (.leaf 755) (.leaf 756))))))))
def tree09 : Tree :=
  (.node 168048743 (.node 168047455 (.node 168047307 (.node 168047199 (.node 168047183 (.node 168047179 (.leaf 758) (.leaf 759)) (.node 168047193 (.leaf
  760) (.node 168047195 (.leaf 761) (.leaf 762)))) (.node 168047219 (.node 168047216 (.leaf 763) (.node 168047217 (.leaf 764) (.leaf 765))) (.node
  168047222 (.leaf 766) (.node 168047223 (.leaf 767) (.leaf 768))))) (.node 168047347 (.node 168047327 (.node 168047311 (.leaf 770) (.node 168047321
  (.leaf 771) (.leaf 772))) (.node 168047344 (.leaf 773) (.node 168047345 (.leaf 774) (.leaf 775)))) (.node 168047437 (.node 168047350 (.leaf 776)
  (.node 168047351 (.leaf 777) (.leaf 778))) (.node 168047439 (.leaf 780) (.node 168047453 (.leaf 781) (.leaf 782)))))) (.node 168048672 (.node
  168047472 (.node 168047467 (.node 168047464 (.leaf 783) (.node 168047465 (.leaf 784) (.leaf 785))) (.node 168047469 (.leaf 786) (.node 168047471
  (.leaf 787) (.leaf 788)))) (.node 168047477 (.node 168047473 (.leaf 789) (.node 168047475 (.leaf 790) (.leaf 791))) (.node 168047478 (.leaf 792)
  (.node 168047479 (.leaf 793) (.leaf 794))))) (.node 168048692 (.node 168048679 (.node 168048673 (.leaf 796) (.node 168048676 (.leaf 797) (.leaf 798)))
  (.node 168048688 (.leaf 799) (.node 168048689 (.leaf 800) (.leaf 801)))) (.node 168048737 (.node 168048694 (.leaf 802) (.node 168048695 (.leaf 803)
  (.leaf 804))) (.node 168048739 (.leaf 806) (.node 168048740 (.leaf 807) (.leaf 808))))))) (.node 168067120 (.node 168048997 (.node 168048759 (.node
  168048755 (.node 168048753 (.leaf 809) (.leaf 810)) (.node 168048756 (.leaf 811) (.node 168048758 (.leaf 812) (.leaf 813)))) (.node 168048948 (.node
  168048932 (.leaf 814) (.node 168048935 (.leaf 816) (.leaf 817))) (.node 168048950 (.leaf 818) (.node 168048951 (.leaf 819) (.leaf 820))))) (.node
  168067072 (.node 168049007 (.node 168048999 (.leaf 822) (.node 168049004 (.leaf 823) (.leaf 824))) (.node 168049013 (.leaf 825) (.node 168049015
  (.leaf 826) (.leaf 827)))) (.node 168067080 (.node 168067073 (.leaf 829) (.node 168067079 (.leaf 830) (.leaf 831))) (.node 168067081 (.leaf 832)
  (.node 168067087 (.leaf 833) (.leaf 834)))))) (.node 168067397 (.node 168067144 (.node 168067127 (.node 168067121 (.leaf 835) (.node 168067126 (.leaf
  836) (.leaf 837))) (.node 168067137 (.leaf 838) (.node 168067143 (.leaf 840) (.leaf 841)))) (.node 168067185 (.node 168067151 (.leaf 1497) (.node
  168067184 (.leaf 842) (.leaf 843))) (.node 168067190 (.leaf 844) (.node 168067191 (.leaf 845) (.leaf 846))))) (.node 168067437 (.node 168067407 (.node
  168067399 (.leaf 848) (.node 168067405 (.leaf 849) (.leaf 850))) (.node 168067432 (.leaf 851) (.node 168067433 (.leaf 852) (.leaf 853)))) (.node
  168067441 (.node 168067439 (.leaf 854) (.node 168067440 (.leaf 855) (.leaf 856))) (.node 168067445 (.leaf 857) (.node 168067446 (.leaf 858) (.leaf
  859))))))))
def tree10 : Tree :=
  (.node 168079451 (.node 168079363 (.node 168069415 (.node 168069168 (.node 168069153 (.node 168069152 (.leaf 860) (.leaf 862)) (.node 168069156 (.leaf
  863) (.node 168069159 (.leaf 864) (.leaf 865)))) (.node 168069174 (.node 168069169 (.leaf 866) (.node 168069172 (.leaf 867) (.leaf 868))) (.node
  168069175 (.leaf 869) (.node 168069412 (.leaf 870) (.leaf 872))))) (.node 168069484 (.node 168069431 (.node 168069428 (.leaf 873) (.node 168069430
  (.leaf 874) (.leaf 875))) (.node 168069477 (.leaf 876) (.node 168069479 (.leaf 878) (.leaf 879)))) (.node 168069495 (.node 168069487 (.leaf 880)
  (.node 168069493 (.leaf 881) (.leaf 882))) (.node 168079360 (.leaf 883) (.node 168079361 (.leaf 885) (.leaf 886)))))) (.node 168079411 (.node
  168079384 (.node 168079369 (.node 168079367 (.leaf 887) (.node 168079368 (.leaf 888) (.leaf 889))) (.node 168079371 (.leaf 890) (.node 168079375
  (.leaf 891) (.leaf 892)))) (.node 168079391 (.node 168079385 (.leaf 893) (.node 168079387 (.leaf 894) (.leaf 895))) (.node 168079408 (.leaf 896)
  (.node 168079409 (.leaf 897) (.leaf 898))))) (.node 168079432 (.node 168079425 (.node 168079414 (.leaf 899) (.node 168079415 (.leaf 900) (.leaf 901)))
  (.node 168079427 (.leaf 903) (.node 168079431 (.leaf 904) (.leaf 905)))) (.node 168079439 (.node 168079433 (.leaf 906) (.node 168079435 (.leaf 907)
  (.leaf 1498))) (.node 168079448 (.leaf 908) (.node 168079449 (.leaf 909) (.leaf 910))))))) (.node 168079687 (.node 168079563 (.node 168079478 (.node
  168079472 (.node 168079455 (.leaf 911) (.leaf 912)) (.node 168079473 (.leaf 913) (.node 168079475 (.leaf 914) (.leaf 915)))) (.node 168079559 (.node
  168079479 (.leaf 916) (.node 168079555 (.leaf 917) (.leaf 919))) (.node 168079560 (.leaf 920) (.node 168079561 (.leaf 921) (.leaf 922))))) (.node
  168079600 (.node 168079577 (.node 168079567 (.leaf 923) (.node 168079576 (.leaf 924) (.leaf 925))) (.node 168079579 (.leaf 926) (.node 168079583
  (.leaf 927) (.leaf 928)))) (.node 168079606 (.node 168079601 (.leaf 929) (.node 168079603 (.leaf 930) (.leaf 931))) (.node 168079607 (.leaf 932)
  (.node 168079685 (.leaf 933) (.leaf 935)))))) (.node 168079721 (.node 168079704 (.node 168079691 (.node 168079688 (.leaf 936) (.node 168079689 (.leaf
  937) (.leaf 938))) (.node 168079693 (.leaf 939) (.node 168079695 (.leaf 940) (.leaf 941)))) (.node 168079709 (.node 168079705 (.leaf 942) (.node
  168079707 (.leaf 943) (.leaf 944))) (.node 168079711 (.leaf 945) (.node 168079720 (.leaf 946) (.leaf 947))))) (.node 168079731 (.node 168079727 (.node
  168079723 (.leaf 948) (.node 168079725 (.leaf 949) (.leaf 950))) (.node 168079728 (.leaf 951) (.node 168079729 (.leaf 952) (.leaf 953)))) (.node
  168079735 (.node 168079733 (.leaf 954) (.node 168079734 (.leaf 955) (.leaf 956))) (.node 168079880 (.leaf 957) (.node 168079881 (.leaf 959) (.leaf
  960))))))))
def tree11 : Tree :=
  (.node 168080241 (.node 168080075 (.node 168079945 (.node 168079903 (.node 168079896 (.node 168079887 (.leaf 961) (.leaf 962)) (.node 168079897 (.leaf
  963) (.node 168079899 (.leaf 964) (.leaf 965)))) (.node 168079923 (.node 168079920 (.leaf 966) (.node 168079921 (.leaf 967) (.leaf 968))) (.node
  168079926 (.leaf 969) (.node 168079927 (.leaf 970) (.leaf 971))))) (.node 168079967 (.node 168079960 (.node 168079947 (.leaf 973) (.node 168079951
  (.leaf 974) (.leaf 975))) (.node 168079961 (.leaf 976) (.node 168079963 (.leaf 977) (.leaf 978)))) (.node 168079987 (.node 168079984 (.leaf 979)
  (.node 168079985 (.leaf 980) (.leaf 981))) (.node 168079990 (.leaf 982) (.node 168079991 (.leaf 983) (.leaf 984)))))) (.node 168080207 (.node
  168080112 (.node 168080089 (.node 168080079 (.leaf 986) (.node 168080088 (.leaf 987) (.leaf 988))) (.node 168080091 (.leaf 989) (.node 168080095
  (.leaf 990) (.leaf 991)))) (.node 168080118 (.node 168080113 (.leaf 992) (.node 168080115 (.leaf 993) (.leaf 994))) (.node 168080119 (.leaf 995)
  (.node 168080205 (.leaf 996) (.leaf 998))))) (.node 168080232 (.node 168080219 (.node 168080216 (.leaf 999) (.node 168080217 (.leaf 1000) (.leaf
  1001))) (.node 168080221 (.leaf 1002) (.node 168080223 (.leaf 1003) (.leaf 1004)))) (.node 168080237 (.node 168080233 (.leaf 1005) (.node 168080235
  (.leaf 1006) (.leaf 1007))) (.node 168080239 (.leaf 1008) (.node 168080240 (.leaf 1009) (.leaf 1010))))))) (.node 168081119 (.node 168080947 (.node
  168080920 (.node 168080245 (.node 168080243 (.leaf 1011) (.leaf 1012)) (.node 168080246 (.leaf 1013) (.node 168080247 (.leaf 1014) (.leaf 1015))))
  (.node 168080927 (.node 168080921 (.leaf 1017) (.node 168080923 (.leaf 1018) (.leaf 1019))) (.node 168080944 (.leaf 1020) (.node 168080945 (.leaf
  1021) (.leaf 1022))))) (.node 168081008 (.node 168080985 (.node 168080950 (.leaf 1023) (.node 168080951 (.leaf 1024) (.leaf 1025))) (.node 168080987
  (.leaf 1027) (.node 168080991 (.leaf 1028) (.leaf 1029)))) (.node 168081014 (.node 168081009 (.leaf 1030) (.node 168081011 (.leaf 1031) (.leaf 1032)))
  (.node 168081015 (.leaf 1033) (.node 168081115 (.leaf 1034) (.leaf 1036)))))) (.node 168081263 (.node 168081245 (.node 168081139 (.node 168081136
  (.leaf 1037) (.node 168081137 (.leaf 1038) (.leaf 1039))) (.node 168081142 (.leaf 1040) (.node 168081143 (.leaf 1041) (.leaf 1042)))) (.node 168081257
  (.node 168081247 (.leaf 1044) (.node 168081256 (.leaf 1045) (.leaf 1046))) (.node 168081259 (.leaf 1047) (.node 168081261 (.leaf 1048) (.leaf
  1049))))) (.node 168081271 (.node 168081267 (.node 168081264 (.leaf 1050) (.node 168081265 (.leaf 1051) (.leaf 1052))) (.node 168081269 (.leaf 1053)
  (.node 168081270 (.leaf 1054) (.leaf 1055)))) (.node 168081443 (.node 168081440 (.leaf 1056) (.node 168081441 (.leaf 1058) (.leaf 1059))) (.node
  168081444 (.leaf 1060) (.node 168081447 (.leaf 1061) (.leaf 1062))))))))
def tree12 : Tree :=
  (.node 168103986 (.node 168081703 (.node 168081523 (.node 168081463 (.node 168081459 (.node 168081457 (.leaf 1063) (.leaf 1064)) (.node 168081460
  (.leaf 1065) (.node 168081462 (.leaf 1066) (.leaf 1067)))) (.node 168081508 (.node 168081505 (.leaf 1068) (.node 168081507 (.leaf 1070) (.leaf 1071)))
  (.node 168081511 (.leaf 1072) (.node 168081521 (.leaf 1073) (.leaf 1074))))) (.node 168081639 (.node 168081527 (.node 168081524 (.leaf 1075) (.node
  168081526 (.leaf 1076) (.leaf 1077))) (.node 168081635 (.leaf 1078) (.node 168081636 (.leaf 1080) (.leaf 1081)))) (.node 168081654 (.node 168081651
  (.leaf 1082) (.node 168081652 (.leaf 1083) (.leaf 1084))) (.node 168081655 (.leaf 1085) (.node 168081700 (.leaf 1086) (.leaf 1088)))))) (.node
  168103938 (.node 168081772 (.node 168081719 (.node 168081716 (.leaf 1089) (.node 168081718 (.leaf 1090) (.leaf 1091))) (.node 168081765 (.leaf 1092)
  (.node 168081767 (.leaf 1094) (.leaf 1095)))) (.node 168081783 (.node 168081775 (.leaf 1096) (.node 168081781 (.leaf 1097) (.leaf 1098))) (.node
  168103936 (.leaf 1099) (.node 168103937 (.leaf 1101) (.leaf 1102))))) (.node 168103952 (.node 168103945 (.node 168103943 (.leaf 1103) (.node 168103944
  (.leaf 1104) (.leaf 1105))) (.node 168103946 (.leaf 1106) (.node 168103951 (.leaf 1107) (.leaf 1108)))) (.node 168103959 (.node 168103953 (.leaf 1109)
  (.node 168103954 (.leaf 1110) (.leaf 1111))) (.node 168103984 (.leaf 1112) (.node 168103985 (.leaf 1113) (.leaf 1114))))))) (.node 168104079 (.node
  168104017 (.node 168104007 (.node 168103991 (.node 168103990 (.leaf 1115) (.leaf 1116)) (.node 168104001 (.leaf 1117) (.node 168104002 (.leaf 1119)
  (.leaf 1120)))) (.node 168104010 (.node 168104008 (.leaf 1121) (.node 168104009 (.leaf 1122) (.leaf 1123))) (.node 168104015 (.leaf 1124) (.node
  168104016 (.leaf 1125) (.leaf 1126))))) (.node 168104055 (.node 168104049 (.node 168104023 (.leaf 1499) (.node 168104048 (.leaf 1127) (.leaf 1128)))
  (.node 168104050 (.leaf 1129) (.node 168104054 (.leaf 1130) (.leaf 1131)))) (.node 168104072 (.node 168104066 (.leaf 1132) (.node 168104071 (.leaf
  1134) (.leaf 1135))) (.node 168104073 (.leaf 1136) (.node 168104074 (.leaf 1137) (.leaf 1138)))))) (.node 168104266 (.node 168104118 (.node 168104112
  (.node 168104080 (.leaf 1139) (.node 168104087 (.leaf 1140) (.leaf 1141))) (.node 168104113 (.leaf 1142) (.node 168104114 (.leaf 1143) (.leaf 1144))))
  (.node 168104263 (.node 168104119 (.leaf 1145) (.node 168104261 (.leaf 1146) (.leaf 1148))) (.node 168104264 (.leaf 1149) (.node 168104265 (.leaf
  1150) (.leaf 1151))))) (.node 168104297 (.node 168104277 (.node 168104269 (.leaf 1152) (.node 168104271 (.leaf 1153) (.leaf 1154))) (.node 168104279
  (.leaf 1155) (.node 168104296 (.leaf 1156) (.leaf 1157)))) (.node 168104303 (.node 168104298 (.leaf 1158) (.node 168104301 (.leaf 1159) (.leaf 1160)))
  (.node 168104304 (.leaf 1161) (.node 168104305 (.leaf 1162) (.leaf 1163))))))))
def tree13 : Tree :=
  (.node 168106103 (.node 168104813 (.node 168104502 (.node 168104457 (.node 168104310 (.node 168104309 (.leaf 1164) (.leaf 1165)) (.node 168104311
  (.leaf 1166) (.node 168104456 (.leaf 1167) (.leaf 1169)))) (.node 168104496 (.node 168104458 (.leaf 1170) (.node 168104463 (.leaf 1171) (.leaf 1172)))
  (.node 168104497 (.leaf 1173) (.node 168104498 (.leaf 1174) (.leaf 1175))))) (.node 168104566 (.node 168104527 (.node 168104503 (.leaf 1176) (.node
  168104521 (.leaf 1177) (.leaf 1179))) (.node 168104560 (.leaf 1180) (.node 168104561 (.leaf 1181) (.leaf 1182)))) (.node 168104783 (.node 168104567
  (.leaf 1183) (.node 168104781 (.leaf 1184) (.leaf 1186))) (.node 168104808 (.leaf 1187) (.node 168104809 (.leaf 1188) (.leaf 1189)))))) (.node
  168106032 (.node 168104823 (.node 168104817 (.node 168104815 (.leaf 1190) (.node 168104816 (.leaf 1191) (.leaf 1192))) (.node 168104821 (.leaf 1193)
  (.node 168104822 (.leaf 1194) (.leaf 1195)))) (.node 168106018 (.node 168106016 (.leaf 1196) (.node 168106017 (.leaf 1198) (.leaf 1199))) (.node
  168106020 (.leaf 1200) (.node 168106023 (.leaf 1201) (.leaf 1202))))) (.node 168106081 (.node 168106036 (.node 168106033 (.leaf 1203) (.node 168106034
  (.leaf 1204) (.leaf 1205))) (.node 168106038 (.leaf 1206) (.node 168106039 (.leaf 1207) (.leaf 1208)))) (.node 168106097 (.node 168106084 (.leaf 1210)
  (.node 168106087 (.leaf 1211) (.leaf 1212))) (.node 168106100 (.leaf 1213) (.node 168106102 (.leaf 1214) (.leaf 1215))))))) (.node 168112145 (.node
  168106359 (.node 168106295 (.node 168106279 (.node 168106276 (.leaf 1216) (.leaf 1218)) (.node 168106292 (.leaf 1219) (.node 168106294 (.leaf 1220)
  (.leaf 1221)))) (.node 168106348 (.node 168106341 (.leaf 1222) (.node 168106343 (.leaf 1224) (.leaf 1225))) (.node 168106351 (.leaf 1226) (.node
  168106357 (.leaf 1227) (.leaf 1228))))) (.node 168112136 (.node 168112130 (.node 168112128 (.leaf 1229) (.node 168112129 (.leaf 1231) (.leaf 1232)))
  (.node 168112131 (.leaf 1233) (.node 168112135 (.leaf 1234) (.leaf 1235)))) (.node 168112139 (.node 168112137 (.leaf 1236) (.node 168112138 (.leaf
  1237) (.leaf 1238))) (.node 168112143 (.leaf 1239) (.node 168112144 (.leaf 1240) (.leaf 1241)))))) (.node 168112179 (.node 168112154 (.node 168112151
  (.node 168112146 (.leaf 1242) (.node 168112147 (.leaf 1243) (.leaf 1244))) (.node 168112152 (.leaf 1245) (.node 168112153 (.leaf 1246) (.leaf 1247))))
  (.node 168112176 (.node 168112155 (.leaf 1248) (.node 168112159 (.leaf 1249) (.leaf 1250))) (.node 168112177 (.leaf 1251) (.node 168112178 (.leaf
  1252) (.leaf 1253))))) (.node 168112199 (.node 168112193 (.node 168112182 (.leaf 1254) (.node 168112183 (.leaf 1255) (.leaf 1256))) (.node 168112194
  (.leaf 1258) (.node 168112195 (.leaf 1259) (.leaf 1260)))) (.node 168112202 (.node 168112200 (.leaf 1261) (.node 168112201 (.leaf 1262) (.leaf 1263)))
  (.node 168112203 (.leaf 1264) (.node 168112207 (.leaf 1265) (.leaf 1266))))))))
def tree14 : Tree :=
  (.node 168112345 (.node 168112272 (.node 168112242 (.node 168112217 (.node 168112211 (.node 168112209 (.leaf 1267) (.leaf 1268)) (.node 168112215
  (.leaf 1500) (.node 168112216 (.leaf 1269) (.leaf 1270)))) (.node 168112223 (.node 168112218 (.leaf 1271) (.node 168112219 (.leaf 1272) (.leaf 1273)))
  (.node 168112240 (.leaf 1274) (.node 168112241 (.leaf 1275) (.leaf 1276))))) (.node 168112263 (.node 168112247 (.node 168112243 (.leaf 1277) (.node
  168112246 (.leaf 1278) (.leaf 1279))) (.node 168112258 (.leaf 1280) (.node 168112259 (.leaf 1282) (.leaf 1283)))) (.node 168112266 (.node 168112264
  (.leaf 1284) (.node 168112265 (.leaf 1285) (.leaf 1286))) (.node 168112267 (.leaf 1287) (.node 168112271 (.leaf 1288) (.leaf 1289)))))) (.node
  168112310 (.node 168112283 (.node 168112280 (.node 168112273 (.leaf 1290) (.node 168112279 (.leaf 1291) (.leaf 1292))) (.node 168112281 (.leaf 1293)
  (.node 168112282 (.leaf 1294) (.leaf 1295)))) (.node 168112305 (.node 168112287 (.leaf 1296) (.node 168112304 (.leaf 1297) (.leaf 1298))) (.node
  168112306 (.leaf 1299) (.node 168112307 (.leaf 1300) (.leaf 1301))))) (.node 168112330 (.node 168112327 (.node 168112311 (.leaf 1302) (.node 168112323
  (.leaf 1303) (.leaf 1305))) (.node 168112328 (.leaf 1306) (.node 168112329 (.leaf 1307) (.leaf 1308)))) (.node 168112337 (.node 168112331 (.leaf 1309)
  (.node 168112335 (.leaf 1310) (.leaf 1311))) (.node 168112343 (.leaf 1312) (.node 168112344 (.leaf 1313) (.leaf 1314))))))) (.node 168112475 (.node
  168112455 (.node 168112369 (.node 168112347 (.node 168112346 (.leaf 1315) (.leaf 1316)) (.node 168112351 (.leaf 1317) (.node 168112368 (.leaf 1318)
  (.leaf 1319)))) (.node 168112374 (.node 168112370 (.leaf 1320) (.node 168112371 (.leaf 1321) (.leaf 1322))) (.node 168112375 (.leaf 1323) (.node
  168112453 (.leaf 1324) (.leaf 1326))))) (.node 168112463 (.node 168112458 (.node 168112456 (.leaf 1327) (.node 168112457 (.leaf 1328) (.leaf 1329)))
  (.node 168112459 (.leaf 1330) (.node 168112461 (.leaf 1331) (.leaf 1332)))) (.node 168112472 (.node 168112469 (.leaf 1333) (.node 168112471 (.leaf
  1334) (.leaf 1335))) (.node 168112473 (.leaf 1336) (.node 168112474 (.leaf 1337) (.leaf 1338)))))) (.node 168112499 (.node 168112491 (.node 168112488
  (.node 168112477 (.leaf 1339) (.node 168112479 (.leaf 1340) (.leaf 1341))) (.node 168112489 (.leaf 1342) (.node 168112490 (.leaf 1343) (.leaf 1344))))
  (.node 168112496 (.node 168112493 (.leaf 1345) (.node 168112495 (.leaf 1346) (.leaf 1347))) (.node 168112497 (.leaf 1348) (.node 168112498 (.leaf
  1349) (.leaf 1350))))) (.node 168112650 (.node 168112503 (.node 168112501 (.leaf 1351) (.node 168112502 (.leaf 1352) (.leaf 1353))) (.node 168112648
  (.leaf 1354) (.node 168112649 (.leaf 1356) (.leaf 1357)))) (.node 168112664 (.node 168112651 (.leaf 1358) (.node 168112655 (.leaf 1359) (.leaf 1360)))
  (.node 168112665 (.leaf 1361) (.node 168112666 (.leaf 1362) (.leaf 1363))))))))
def tree15 : Tree :=
  (.node 168112991 (.node 168112779 (.node 168112719 (.node 168112691 (.node 168112688 (.node 168112671 (.leaf 1364) (.leaf 1365)) (.node 168112689
  (.leaf 1366) (.node 168112690 (.leaf 1367) (.leaf 1368)))) (.node 168112713 (.node 168112694 (.leaf 1369) (.node 168112695 (.leaf 1370) (.leaf 1371)))
  (.node 168112714 (.leaf 1373) (.node 168112715 (.leaf 1374) (.leaf 1375))))) (.node 168112753 (.node 168112731 (.node 168112728 (.leaf 1376) (.node
  168112729 (.leaf 1377) (.leaf 1378))) (.node 168112735 (.leaf 1379) (.node 168112752 (.leaf 1380) (.leaf 1381)))) (.node 168112758 (.node 168112754
  (.leaf 1382) (.node 168112755 (.leaf 1383) (.leaf 1384))) (.node 168112759 (.leaf 1385) (.node 168112778 (.leaf 1386) (.leaf 1388)))))) (.node
  168112847 (.node 168112817 (.node 168112793 (.node 168112783 (.leaf 1389) (.node 168112792 (.leaf 1390) (.leaf 1391))) (.node 168112799 (.leaf 1392)
  (.node 168112816 (.leaf 1393) (.leaf 1394)))) (.node 168112822 (.node 168112818 (.leaf 1395) (.node 168112819 (.leaf 1396) (.leaf 1397))) (.node
  168112823 (.leaf 1398) (.node 168112843 (.leaf 1399) (.leaf 1401))))) (.node 168112883 (.node 168112880 (.node 168112857 (.leaf 1402) (.node 168112863
  (.leaf 1403) (.leaf 1404))) (.node 168112881 (.leaf 1405) (.node 168112882 (.leaf 1406) (.leaf 1407)))) (.node 168112973 (.node 168112886 (.leaf 1408)
  (.node 168112887 (.leaf 1409) (.leaf 1410))) (.node 168112975 (.leaf 1412) (.node 168112989 (.leaf 1413) (.leaf 1414))))))) (.node 168114227 (.node
  168113013 (.node 168113005 (.node 168113001 (.node 168113000 (.leaf 1415) (.leaf 1416)) (.node 168113002 (.leaf 1417) (.node 168113003 (.leaf 1418)
  (.leaf 1419)))) (.node 168113009 (.node 168113007 (.leaf 1420) (.node 168113008 (.leaf 1421) (.leaf 1422))) (.node 168113010 (.leaf 1423) (.node
  168113011 (.leaf 1424) (.leaf 1425))))) (.node 168114211 (.node 168114208 (.node 168113014 (.leaf 1426) (.node 168113015 (.leaf 1427) (.leaf 1428)))
  (.node 168114209 (.leaf 1430) (.node 168114210 (.leaf 1431) (.leaf 1432)))) (.node 168114224 (.node 168114212 (.leaf 1433) (.node 168114215 (.leaf
  1434) (.leaf 1435))) (.node 168114225 (.leaf 1436) (.node 168114226 (.leaf 1437) (.leaf 1438)))))) (.node 168114295 (.node 168114276 (.node 168114231
  (.node 168114228 (.leaf 1439) (.node 168114230 (.leaf 1440) (.leaf 1441))) (.node 168114273 (.leaf 1442) (.node 168114275 (.leaf 1444) (.leaf 1445))))
  (.node 168114291 (.node 168114279 (.leaf 1446) (.node 168114289 (.leaf 1447) (.leaf 1448))) (.node 168114292 (.leaf 1449) (.node 168114294 (.leaf
  1450) (.leaf 1451))))) (.node 168114533 (.node 168114484 (.node 168114468 (.leaf 1452) (.node 168114471 (.leaf 1454) (.leaf 1455))) (.node 168114486
  (.leaf 1456) (.node 168114487 (.leaf 1457) (.leaf 1458)))) (.node 168114543 (.node 168114535 (.leaf 1460) (.node 168114540 (.leaf 1461) (.leaf 1462)))
  (.node 168114549 (.leaf 1463) (.node 168114551 (.leaf 1464) (.leaf 1465))))))))

def places : Tree :=
  (.node 168039247 (.node 167837751 (.node 2625633 (.node 2364005 tree00 tree01) (.node 167784448 tree02 tree03)) (.node 167850344 (.node 167846071
  tree04 tree05) (.node 167851885 tree06 tree07))) (.node 168081456 (.node 168067447 (.node 168047177 tree08 tree09) (.node 168079883 tree10 tree11))
  (.node 168112208 (.node 168104306 tree12 tree13) (.node 168112667 tree14 tree15))))

end Sched
