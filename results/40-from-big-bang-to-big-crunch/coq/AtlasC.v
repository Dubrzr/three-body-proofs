(* Les calculs acceptes donnent les maillons du chemin qui va du manege a la triple collision. *)
From Coq Require Import Reals ZArith Lra Lia List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Flot Code Bouts Sym Code6 Depart6 Vol6 Fam6 Lien6 Contr6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Chemin9 Real9 Suite9 Repos9 Vers9 Don9 Atlas9 Miroir10.
Require Import DepE ArrE TrajE ContrE NormE LienE Suivi Queue LetC DonC DonD VA VEt VE0 VE1 VE2 VE3 VE4 VE5 VE6 VE7 VE8 VE9 VE10.
Require Import VC0 VC1 VC2 VC3 VC4 VC5 VC6 VC7 VC8 VC9 VC10 VC11 VC12 VC13 VC14 VC15 VC16 VC17 VC18 VC19 VC20 VC21 VC22 VC23 VC24 VC25 VC26 VC27 VC28 VC29 VC30 VC31 VC32 VC33 VC34 VC35 VC36 VC37 VC38 VC39 VC40 VC41 VC42 VC43 VC44 VC45 VC46 VC47 VC48 VC49 VC50 VC51 VC52 VC53 VC54 VC55 VC56 VC57 VC58 VC59 VC60 VC61 VC62 VC63 VC64 VC65 VC66 VC67 VC68 VC69 VC70 VC71 VC72 VC73 VC74 VC75 VC76 VC77 VC78 VC79 VC80 VC81 VC82 VC83 VC84 VC85 VC86 VC87 VC88 VC89 VC90 VC91 VC92 VC93 VC94 VC95 VC96 VC97 VC98 VC99 VC100 VC101 VC102 VC103 VC104 VC105 VC106 VC107 VC108 VC109 VC110 VC111 VC112 VC113 VC114 VC115 VC116 VC117 VC118 VC119 VC120 VC121 VC122 VC123 VC124 VC125 VC126 VC127 VC128 VC129 VC130 VC131 VC132 VC133.
Import ListNotations. Open Scope R_scope.
Definition posC (i:nat) : pos := nth i [pP0;pC1;pC2;pC3;pC4;pC5;pC6;pC7;pC8;pC9;pC10;pC11;pC12;pC13;pC14;pC15;pC16;pC17;pC18;pC19;pC20;pC21;pC22;pC23;pC24;pC25;pC26;pC27;pC28;pC29;pC30;pC31;pC32;pC33;pC34;pC35;pC36;pC37;pC38;pC39;pC40;pC41;pC42;pC43;pC44;pC45;pC46;pC47;pC48;pC49;pC50;pC51;pC52;pC53;pC54;pC55;pC56;pC57;pC58;pC59;pC60;pC61;pC62;pC63;pC64;pC65;pC66;pC67;pC68;pC69;pC70;pC71;pC72;pC73;pC74;pC75;pC76;pC77;pC78;pC79;pC80;pC81;pC82;pC83;pC84;pC85;pC86;pC87;pC88;pC89;pC90;pC91;pC92;pC93;pC94;pC95;pC96;pC97;pC98;pC99;pC100;pC101;pC102;pC103;pC104;pC105;pC106;pC107;pC108;pC109;pC110;pC111;pC112;pC113;pC114;pC115;pC116;pC117;pC118;pC119;pC120;pC121;pC122;pC123;pC124;pC125;pC126;pC127;pC128;pC129;pC130;pC131;pC132;pC133;pD] pP0.
Lemma mC0 : mail (v_k vC0) pP0 pC1. Proof. fini versO okC0 vC0. Qed.
Lemma mC1 : mail (v_k vC1) pC1 pC2. Proof. fini versC okC1 vC1. Qed.
Lemma mC2 : mail (v_k vC2) pC2 pC3. Proof. fini versC okC2 vC2. Qed.
Lemma mC3 : mail (v_k vC3) pC3 pC4. Proof. fini versC okC3 vC3. Qed.
Lemma mC4 : mail (v_k vC4) pC4 pC5. Proof. fini versC okC4 vC4. Qed.
Lemma mC5 : mail (v_k vC5) pC5 pC6. Proof. fini versC okC5 vC5. Qed.
Lemma mC6 : mail (v_k vC6) pC6 pC7. Proof. fini versC okC6 vC6. Qed.
Lemma mC7 : mail (v_k vC7) pC7 pC8. Proof. fini versC okC7 vC7. Qed.
Lemma mC8 : mail (v_k vC8) pC8 pC9. Proof. fini versC okC8 vC8. Qed.
Lemma mC9 : mail (v_k vC9) pC9 pC10. Proof. fini versC okC9 vC9. Qed.
Lemma mC10 : mail (v_k vC10) pC10 pC11. Proof. fini versC okC10 vC10. Qed.
Lemma mC11 : mail (v_k vC11) pC11 pC12. Proof. fini versC okC11 vC11. Qed.
Lemma mC12 : mail (v_k vC12) pC12 pC13. Proof. fini versC okC12 vC12. Qed.
Lemma mC13 : mail (v_k vC13) pC13 pC14. Proof. fini versC okC13 vC13. Qed.
Lemma mC14 : mail (v_k vC14) pC14 pC15. Proof. fini versC okC14 vC14. Qed.
Lemma mC15 : mail (v_k vC15) pC15 pC16. Proof. fini versC okC15 vC15. Qed.
Lemma mC16 : mail (v_k vC16) pC16 pC17. Proof. fini versC okC16 vC16. Qed.
Lemma mC17 : mail (v_k vC17) pC17 pC18. Proof. fini versC okC17 vC17. Qed.
Lemma mC18 : mail (v_k vC18) pC18 pC19. Proof. fini versC okC18 vC18. Qed.
Lemma mC19 : mail (v_k vC19) pC19 pC20. Proof. fini versC okC19 vC19. Qed.
Lemma mC20 : mail (v_k vC20) pC20 pC21. Proof. fini versC okC20 vC20. Qed.
Lemma mC21 : mail (v_k vC21) pC21 pC22. Proof. fini versC okC21 vC21. Qed.
Lemma mC22 : mail (v_k vC22) pC22 pC23. Proof. fini versC okC22 vC22. Qed.
Lemma mC23 : mail (v_k vC23) pC23 pC24. Proof. fini versC okC23 vC23. Qed.
Lemma mC24 : mail (v_k vC24) pC24 pC25. Proof. fini versC okC24 vC24. Qed.
Lemma mC25 : mail (v_k vC25) pC25 pC26. Proof. fini versC okC25 vC25. Qed.
Lemma mC26 : mail (v_k vC26) pC26 pC27. Proof. fini versC okC26 vC26. Qed.
Lemma mC27 : mail (v_k vC27) pC27 pC28. Proof. fini versC okC27 vC27. Qed.
Lemma mC28 : mail (v_k vC28) pC28 pC29. Proof. fini versC okC28 vC28. Qed.
Lemma mC29 : mail (v_k vC29) pC29 pC30. Proof. fini versC okC29 vC29. Qed.
Lemma mC30 : mail (v_k vC30) pC30 pC31. Proof. fini versC okC30 vC30. Qed.
Lemma mC31 : mail (v_k vC31) pC31 pC32. Proof. fini versC okC31 vC31. Qed.
Lemma mC32 : mail (v_k vC32) pC32 pC33. Proof. fini versC okC32 vC32. Qed.
Lemma mC33 : mail (v_k vC33) pC33 pC34. Proof. fini versC okC33 vC33. Qed.
Lemma mC34 : mail (v_k vC34) pC34 pC35. Proof. fini versC okC34 vC34. Qed.
Lemma mC35 : mail (v_k vC35) pC35 pC36. Proof. fini versC okC35 vC35. Qed.
Lemma mC36 : mail (v_k vC36) pC36 pC37. Proof. fini versC okC36 vC36. Qed.
Lemma mC37 : mail (v_k vC37) pC37 pC38. Proof. fini versC okC37 vC37. Qed.
Lemma mC38 : mail (v_k vC38) pC38 pC39. Proof. fini versC okC38 vC38. Qed.
Lemma mC39 : mail (v_k vC39) pC39 pC40. Proof. fini versC okC39 vC39. Qed.
Lemma mC40 : mail (v_k vC40) pC40 pC41. Proof. fini versC okC40 vC40. Qed.
Lemma mC41 : mail (v_k vC41) pC41 pC42. Proof. fini versC okC41 vC41. Qed.
Lemma mC42 : mail (v_k vC42) pC42 pC43. Proof. fini versC okC42 vC42. Qed.
Lemma mC43 : mail (v_k vC43) pC43 pC44. Proof. fini versC okC43 vC43. Qed.
Lemma mC44 : mail (v_k vC44) pC44 pC45. Proof. fini versC okC44 vC44. Qed.
Lemma mC45 : mail (v_k vC45) pC45 pC46. Proof. fini versC okC45 vC45. Qed.
Lemma mC46 : mail (v_k vC46) pC46 pC47. Proof. fini versC okC46 vC46. Qed.
Lemma mC47 : mail (v_k vC47) pC47 pC48. Proof. fini versC okC47 vC47. Qed.
Lemma mC48 : mail (v_k vC48) pC48 pC49. Proof. fini versC okC48 vC48. Qed.
Lemma mC49 : mail (v_k vC49) pC49 pC50. Proof. fini versC okC49 vC49. Qed.
Lemma mC50 : mail (v_k vC50) pC50 pC51. Proof. fini versC okC50 vC50. Qed.
Lemma mC51 : mail (v_k vC51) pC51 pC52. Proof. fini versC okC51 vC51. Qed.
Lemma mC52 : mail (v_k vC52) pC52 pC53. Proof. fini versC okC52 vC52. Qed.
Lemma mC53 : mail (v_k vC53) pC53 pC54. Proof. fini versC okC53 vC53. Qed.
Lemma mC54 : mail (v_k vC54) pC54 pC55. Proof. fini versC okC54 vC54. Qed.
Lemma mC55 : mail (v_k vC55) pC55 pC56. Proof. fini versC okC55 vC55. Qed.
Lemma mC56 : mail (v_k vC56) pC56 pC57. Proof. fini versC okC56 vC56. Qed.
Lemma mC57 : mail (v_k vC57) pC57 pC58. Proof. fini versC okC57 vC57. Qed.
Lemma mC58 : mail (v_k vC58) pC58 pC59. Proof. fini versC okC58 vC58. Qed.
Lemma mC59 : mail (v_k vC59) pC59 pC60. Proof. fini versC okC59 vC59. Qed.
Lemma mC60 : mail (v_k vC60) pC60 pC61. Proof. fini versC okC60 vC60. Qed.
Lemma mC61 : mail (v_k vC61) pC61 pC62. Proof. fini versC okC61 vC61. Qed.
Lemma mC62 : mail (v_k vC62) pC62 pC63. Proof. fini versC okC62 vC62. Qed.
Lemma mC63 : mail (v_k vC63) pC63 pC64. Proof. fini versC okC63 vC63. Qed.
Lemma mC64 : mail (v_k vC64) pC64 pC65. Proof. fini versC okC64 vC64. Qed.
Lemma mC65 : mail (v_k vC65) pC65 pC66. Proof. fini versC okC65 vC65. Qed.
Lemma mC66 : mail (v_k vC66) pC66 pC67. Proof. fini versC okC66 vC66. Qed.
Lemma mC67 : mail (v_k vC67) pC67 pC68. Proof. fini versC okC67 vC67. Qed.
Lemma mC68 : mail (v_k vC68) pC68 pC69. Proof. fini versC okC68 vC68. Qed.
Lemma mC69 : mail (v_k vC69) pC69 pC70. Proof. fini versC okC69 vC69. Qed.
Lemma mC70 : mail (v_k vC70) pC70 pC71. Proof. fini versC okC70 vC70. Qed.
Lemma mC71 : mail (v_k vC71) pC71 pC72. Proof. fini versC okC71 vC71. Qed.
Lemma mC72 : mail (v_k vC72) pC72 pC73. Proof. fini versC okC72 vC72. Qed.
Lemma mC73 : mail (v_k vC73) pC73 pC74. Proof. fini versC okC73 vC73. Qed.
Lemma mC74 : mail (v_k vC74) pC74 pC75. Proof. fini versC okC74 vC74. Qed.
Lemma mC75 : mail (v_k vC75) pC75 pC76. Proof. fini versC okC75 vC75. Qed.
Lemma mC76 : mail (v_k vC76) pC76 pC77. Proof. fini versC okC76 vC76. Qed.
Lemma mC77 : mail (v_k vC77) pC77 pC78. Proof. fini versC okC77 vC77. Qed.
Lemma mC78 : mail (v_k vC78) pC78 pC79. Proof. fini versC okC78 vC78. Qed.
Lemma mC79 : mail (v_k vC79) pC79 pC80. Proof. fini versC okC79 vC79. Qed.
Lemma mC80 : mail (v_k vC80) pC80 pC81. Proof. fini versC okC80 vC80. Qed.
Lemma mC81 : mail (v_k vC81) pC81 pC82. Proof. fini versC okC81 vC81. Qed.
Lemma mC82 : mail (v_k vC82) pC82 pC83. Proof. fini versC okC82 vC82. Qed.
Lemma mC83 : mail (v_k vC83) pC83 pC84. Proof. fini versC okC83 vC83. Qed.
Lemma mC84 : mail (v_k vC84) pC84 pC85. Proof. fini versC okC84 vC84. Qed.
Lemma mC85 : mail (v_k vC85) pC85 pC86. Proof. fini versC okC85 vC85. Qed.
Lemma mC86 : mail (v_k vC86) pC86 pC87. Proof. fini versC okC86 vC86. Qed.
Lemma mC87 : mail (v_k vC87) pC87 pC88. Proof. fini versC okC87 vC87. Qed.
Lemma mC88 : mail (v_k vC88) pC88 pC89. Proof. fini versC okC88 vC88. Qed.
Lemma mC89 : mail (v_k vC89) pC89 pC90. Proof. fini versC okC89 vC89. Qed.
Lemma mC90 : mail (v_k vC90) pC90 pC91. Proof. fini versC okC90 vC90. Qed.
Lemma mC91 : mail (v_k vC91) pC91 pC92. Proof. fini versC okC91 vC91. Qed.
Lemma mC92 : mail (v_k vC92) pC92 pC93. Proof. fini versC okC92 vC92. Qed.
Lemma mC93 : mail (v_k vC93) pC93 pC94. Proof. fini versC okC93 vC93. Qed.
Lemma mC94 : mail (v_k vC94) pC94 pC95. Proof. fini versC okC94 vC94. Qed.
Lemma mC95 : mail (v_k vC95) pC95 pC96. Proof. fini versC okC95 vC95. Qed.
Lemma mC96 : mail (v_k vC96) pC96 pC97. Proof. fini versC okC96 vC96. Qed.
Lemma mC97 : mail (v_k vC97) pC97 pC98. Proof. fini versC okC97 vC97. Qed.
Lemma mC98 : mail (v_k vC98) pC98 pC99. Proof. fini versC okC98 vC98. Qed.
Lemma mC99 : mail (v_k vC99) pC99 pC100. Proof. fini versC okC99 vC99. Qed.
Lemma mC100 : mail (v_k vC100) pC100 pC101. Proof. fini versC okC100 vC100. Qed.
Lemma mC101 : mail (v_k vC101) pC101 pC102. Proof. fini versC okC101 vC101. Qed.
Lemma mC102 : mail (v_k vC102) pC102 pC103. Proof. fini versC okC102 vC102. Qed.
Lemma mC103 : mail (v_k vC103) pC103 pC104. Proof. fini versC okC103 vC103. Qed.
Lemma mC104 : mail (v_k vC104) pC104 pC105. Proof. fini versC okC104 vC104. Qed.
Lemma mC105 : mail (v_k vC105) pC105 pC106. Proof. fini versC okC105 vC105. Qed.
Lemma mC106 : mail (v_k vC106) pC106 pC107. Proof. fini versC okC106 vC106. Qed.
Lemma mC107 : mail (v_k vC107) pC107 pC108. Proof. fini versC okC107 vC107. Qed.
Lemma mC108 : mail (v_k vC108) pC108 pC109. Proof. fini versC okC108 vC108. Qed.
Lemma mC109 : mail (v_k vC109) pC109 pC110. Proof. fini versC okC109 vC109. Qed.
Lemma mC110 : mail (v_k vC110) pC110 pC111. Proof. fini versC okC110 vC110. Qed.
Lemma mC111 : mail (v_k vC111) pC111 pC112. Proof. fini versC okC111 vC111. Qed.
Lemma mC112 : mail (v_k vC112) pC112 pC113. Proof. fini versC okC112 vC112. Qed.
Lemma mC113 : mail (v_k vC113) pC113 pC114. Proof. fini versC okC113 vC113. Qed.
Lemma mC114 : mail (v_k vC114) pC114 pC115. Proof. fini versC okC114 vC114. Qed.
Lemma mC115 : mail (v_k vC115) pC115 pC116. Proof. fini versC okC115 vC115. Qed.
Lemma mC116 : mail (v_k vC116) pC116 pC117. Proof. fini versC okC116 vC116. Qed.
Lemma mC117 : mail (v_k vC117) pC117 pC118. Proof. fini versC okC117 vC117. Qed.
Lemma mC118 : mail (v_k vC118) pC118 pC119. Proof. fini versC okC118 vC118. Qed.
Lemma mC119 : mail (v_k vC119) pC119 pC120. Proof. fini versC okC119 vC119. Qed.
Lemma mC120 : mail (v_k vC120) pC120 pC121. Proof. fini versC okC120 vC120. Qed.
Lemma mC121 : mail (v_k vC121) pC121 pC122. Proof. fini versC okC121 vC121. Qed.
Lemma mC122 : mail (v_k vC122) pC122 pC123. Proof. fini versC okC122 vC122. Qed.
Lemma mC123 : mail (v_k vC123) pC123 pC124. Proof. fini versC okC123 vC123. Qed.
Lemma mC124 : mail (v_k vC124) pC124 pC125. Proof. fini versC okC124 vC124. Qed.
Lemma mC125 : mail (v_k vC125) pC125 pC126. Proof. fini versC okC125 vC125. Qed.
Lemma mC126 : mail (v_k vC126) pC126 pC127. Proof. fini versC okC126 vC126. Qed.
Lemma mC127 : mail (v_k vC127) pC127 pC128. Proof. fini versC okC127 vC127. Qed.
Lemma mC128 : mail (v_k vC128) pC128 pC129. Proof. fini versC okC128 vC128. Qed.
Lemma mC129 : mail (v_k vC129) pC129 pC130. Proof. fini versC okC129 vC129. Qed.
Lemma mC130 : mail (v_k vC130) pC130 pC131. Proof. fini versC okC130 vC130. Qed.
Lemma mC131 : mail (v_k vC131) pC131 pC132. Proof. fini versC okC131 vC131. Qed.
Lemma mC132 : mail (v_k vC132) pC132 pC133. Proof. fini versC okC132 vC132. Qed.
Lemma mC133 : mail (v_k vC133) pC133 pD. Proof. fini versC okC133 vC133. Qed.
Lemma mCi i : (i<nC)%nat -> mail (kC i) (posC i) (posC (S i)).
Proof. intro H. unfold nC in H. destruct i as [|i]; [exact mC0|]. destruct i as [|i]; [exact mC1|]. destruct i as [|i]; [exact mC2|]. destruct i as [|i]; [exact mC3|]. destruct i as [|i]; [exact mC4|]. destruct i as [|i]; [exact mC5|]. destruct i as [|i]; [exact mC6|]. destruct i as [|i]; [exact mC7|]. destruct i as [|i]; [exact mC8|]. destruct i as [|i]; [exact mC9|]. destruct i as [|i]; [exact mC10|]. destruct i as [|i]; [exact mC11|]. destruct i as [|i]; [exact mC12|]. destruct i as [|i]; [exact mC13|]. destruct i as [|i]; [exact mC14|]. destruct i as [|i]; [exact mC15|]. destruct i as [|i]; [exact mC16|]. destruct i as [|i]; [exact mC17|]. destruct i as [|i]; [exact mC18|]. destruct i as [|i]; [exact mC19|]. destruct i as [|i]; [exact mC20|]. destruct i as [|i]; [exact mC21|]. destruct i as [|i]; [exact mC22|]. destruct i as [|i]; [exact mC23|]. destruct i as [|i]; [exact mC24|]. destruct i as [|i]; [exact mC25|]. destruct i as [|i]; [exact mC26|]. destruct i as [|i]; [exact mC27|]. destruct i as [|i]; [exact mC28|]. destruct i as [|i]; [exact mC29|]. destruct i as [|i]; [exact mC30|]. destruct i as [|i]; [exact mC31|]. destruct i as [|i]; [exact mC32|]. destruct i as [|i]; [exact mC33|]. destruct i as [|i]; [exact mC34|]. destruct i as [|i]; [exact mC35|]. destruct i as [|i]; [exact mC36|]. destruct i as [|i]; [exact mC37|]. destruct i as [|i]; [exact mC38|]. destruct i as [|i]; [exact mC39|]. destruct i as [|i]; [exact mC40|]. destruct i as [|i]; [exact mC41|]. destruct i as [|i]; [exact mC42|]. destruct i as [|i]; [exact mC43|]. destruct i as [|i]; [exact mC44|]. destruct i as [|i]; [exact mC45|]. destruct i as [|i]; [exact mC46|]. destruct i as [|i]; [exact mC47|]. destruct i as [|i]; [exact mC48|]. destruct i as [|i]; [exact mC49|]. destruct i as [|i]; [exact mC50|]. destruct i as [|i]; [exact mC51|]. destruct i as [|i]; [exact mC52|]. destruct i as [|i]; [exact mC53|]. destruct i as [|i]; [exact mC54|]. destruct i as [|i]; [exact mC55|]. destruct i as [|i]; [exact mC56|]. destruct i as [|i]; [exact mC57|]. destruct i as [|i]; [exact mC58|]. destruct i as [|i]; [exact mC59|]. destruct i as [|i]; [exact mC60|]. destruct i as [|i]; [exact mC61|]. destruct i as [|i]; [exact mC62|]. destruct i as [|i]; [exact mC63|]. destruct i as [|i]; [exact mC64|]. destruct i as [|i]; [exact mC65|]. destruct i as [|i]; [exact mC66|]. destruct i as [|i]; [exact mC67|]. destruct i as [|i]; [exact mC68|]. destruct i as [|i]; [exact mC69|]. destruct i as [|i]; [exact mC70|]. destruct i as [|i]; [exact mC71|]. destruct i as [|i]; [exact mC72|]. destruct i as [|i]; [exact mC73|]. destruct i as [|i]; [exact mC74|]. destruct i as [|i]; [exact mC75|]. destruct i as [|i]; [exact mC76|]. destruct i as [|i]; [exact mC77|]. destruct i as [|i]; [exact mC78|]. destruct i as [|i]; [exact mC79|]. destruct i as [|i]; [exact mC80|]. destruct i as [|i]; [exact mC81|]. destruct i as [|i]; [exact mC82|]. destruct i as [|i]; [exact mC83|]. destruct i as [|i]; [exact mC84|]. destruct i as [|i]; [exact mC85|]. destruct i as [|i]; [exact mC86|]. destruct i as [|i]; [exact mC87|]. destruct i as [|i]; [exact mC88|]. destruct i as [|i]; [exact mC89|]. destruct i as [|i]; [exact mC90|]. destruct i as [|i]; [exact mC91|]. destruct i as [|i]; [exact mC92|]. destruct i as [|i]; [exact mC93|]. destruct i as [|i]; [exact mC94|]. destruct i as [|i]; [exact mC95|]. destruct i as [|i]; [exact mC96|]. destruct i as [|i]; [exact mC97|]. destruct i as [|i]; [exact mC98|]. destruct i as [|i]; [exact mC99|]. destruct i as [|i]; [exact mC100|]. destruct i as [|i]; [exact mC101|]. destruct i as [|i]; [exact mC102|]. destruct i as [|i]; [exact mC103|]. destruct i as [|i]; [exact mC104|]. destruct i as [|i]; [exact mC105|]. destruct i as [|i]; [exact mC106|]. destruct i as [|i]; [exact mC107|]. destruct i as [|i]; [exact mC108|]. destruct i as [|i]; [exact mC109|]. destruct i as [|i]; [exact mC110|]. destruct i as [|i]; [exact mC111|]. destruct i as [|i]; [exact mC112|]. destruct i as [|i]; [exact mC113|]. destruct i as [|i]; [exact mC114|]. destruct i as [|i]; [exact mC115|]. destruct i as [|i]; [exact mC116|]. destruct i as [|i]; [exact mC117|]. destruct i as [|i]; [exact mC118|]. destruct i as [|i]; [exact mC119|]. destruct i as [|i]; [exact mC120|]. destruct i as [|i]; [exact mC121|]. destruct i as [|i]; [exact mC122|]. destruct i as [|i]; [exact mC123|]. destruct i as [|i]; [exact mC124|]. destruct i as [|i]; [exact mC125|]. destruct i as [|i]; [exact mC126|]. destruct i as [|i]; [exact mC127|]. destruct i as [|i]; [exact mC128|]. destruct i as [|i]; [exact mC129|]. destruct i as [|i]; [exact mC130|]. destruct i as [|i]; [exact mC131|]. destruct i as [|i]; [exact mC132|]. destruct i as [|i]; [exact mC133|]. exfalso; lia. Qed.
Definition cC (i:nat) := carte P_ (posC i).
Theorem atlasC : exists (N:nat->v4->v4->R->i5->R) (T:nat->R->R), forall i, (i<nC)%nat -> maillon tm9 (kC i) (cC i) (cC (S i)) (N i) (T i).
Proof. pose (x0 := ((fun _ _ _ _ => 0),(fun _ => 0)) : (v4->v4->R->i5->R)*(R->R)). destruct (choix_fini _ x0 (fun i x => maillon tm9 (kC i) (cC i) (cC (S i)) (fst x) (snd x)) nC) as [f F]. { intros i Hi. destruct (mCi i Hi) as [x [Hx _]]. exists x. exact Hx. } exists (fun i => fst (f i)),(fun i => snd (f i)). exact F. Qed.
Definition pEn (k:nat) : pos := nth k [pE0;pE1;pE2;pE3;pE4;pE5;pE6;pE7;pE8;pE9;pE10] pEt.
Definition vEn (k:nat) : vol6 := nth k [vE0;vE1;vE2;vE3;vE4;vE5;vE6;vE7;vE8;vE9;vE10] vEt.
Definition cEn (k:nat) := carte P_ (pEn k).
Definition NEn (k:nat) := NEx P_ 16 2 (pEn k) (pEn (S k)) (vEn k) kc_ (hk k).
Definition TEn (k:nat) (t:R) := TE P_ (vEn k) t.
Lemma hsok : Num.inb P_ Sc_ hs (hsB P_ Sc_). Proof. apply hsB_ok. exact D1. exact D2. Qed.
Ltac pz := intro; discriminate.
Theorem atlasA : exists NA, maA cEn (cC nC) NA (TE P_ vA).
Proof. destruct (lienA_thm P_ Sc_ D1 D2 czS czS_ok iM_ iD_ N0_ n10_ m90_ d60_ EO1 EO2 EO3 N_ n1_ m9_ d6_ ES1 ES2 ES3 4096 8 ltac:(pz) ltac:(pz) (hsB P_ Sc_) hsok pD pE0 vA kc_ 53 kb_ okA) as [Nw [C H]]. exists Nw. split. exact C. exact H. Qed.
Lemma maE_le k1 k B TM K0 B' TM' K0' : B<=B' -> TM<=TM' -> K0<=K0' -> maE cEn NEn TEn B TM K0 k1 k -> maE cEn NEn TEn B' TM' K0' k1 k.
Proof. intros hB hT hK [H1 [H2 [H3 [H4 H5]]]]. split; auto. split; auto. split. { intros z t Hz Ht. destruct (H3 z t Hz Ht) as [y Hy]. exists y. now apply tenu_le with B. }
 split. { intros z z' de Hz Hz' Hd p c. eapply Rle_trans; [apply (H4 z z' de Hz Hz' Hd)|]. apply Rmult_le_compat_r; auto. eapply Rle_trans; [apply Rabs_pos|exact (Hd K1)]. }
 intros z z' t Hz Hz' Ht F. destruct (H5 z z' t Hz Hz' Ht F) as [a [b [y [c d]]]]. split; auto. split. lra. exists y. split; auto. now apply tenu_le with B. Qed.
Lemma un_124 : Num.un P_ = IZR (2^124). Proof. reflexivity. Qed.
Ltac boule k m := apply mk_ok; [exact D1|exact D2|]; rewrite un_124; let v := eval vm_compute in (zz m) in change (zz m) with v; change (zz 0%bigZ) with 0%Z; let w := eval vm_compute in (2^124)%Z in change (2^124)%Z with w;
 match goal with |- Rabs ?x<=_ => replace x with 0; [rewrite Rabs_R0; apply Rle_refl|unfold hk; simpl pow; field] end.
Ltac maill ok H := destruct (lienE_thm P_ Sc_ D1 D2 czS czS_ok iM_ iD_ N0_ n10_ m90_ d60_ EO1 EO2 EO3 N_ n1_ m9_ d6_ ES1 ES2 ES3 16 2 ltac:(pz) ltac:(pz) (hsB P_ Sc_) hsok _ _ _ _ _ _ _ ok) as [B [TM [K [b0 [k0 H]]]]].
Lemma hb0 : Num.inb P_ Sc_ (hk 0) hE0. Proof. unfold hE0. boule 0 ((-332306998946228968225951765070086144))%bigZ. Qed.
Lemma mE0 : exists B TM K, 0<=B /\ 0<=K /\ maE cEn NEn TEn B TM K 11 0.
Proof. maill okE0 H. exists B,TM,K. split; auto. split; auto. destruct (H (hk 0) hb0) as [c [_ [t [l s]]]]. split. exact c. split. intro; exfalso; lia. split. exact t. split. exact l. exact s. Qed.
Lemma hb1 : Num.inb P_ Sc_ (hk 1) hE1. Proof. unfold hE1. boule 1 ((-83076749736557242056487941267521536))%bigZ. Qed.
Lemma mE1 : exists B TM K, 0<=B /\ 0<=K /\ maE cEn NEn TEn B TM K 11 1.
Proof. maill okE1 H. exists B,TM,K. split; auto. split; auto. destruct (H (hk 1) hb1) as [c [_ [t [l s]]]]. split. exact c. split. intro; exfalso; lia. split. exact t. split. exact l. exact s. Qed.
Lemma hb2 : Num.inb P_ Sc_ (hk 2) hE2. Proof. unfold hE2. boule 2 ((-20769187434139310514121985316880384))%bigZ. Qed.
Lemma mE2 : exists B TM K, 0<=B /\ 0<=K /\ maE cEn NEn TEn B TM K 11 2.
Proof. maill okE2 H. exists B,TM,K. split; auto. split; auto. destruct (H (hk 2) hb2) as [c [_ [t [l s]]]]. split. exact c. split. intro; exfalso; lia. split. exact t. split. exact l. exact s. Qed.
Lemma hb3 : Num.inb P_ Sc_ (hk 3) hE3. Proof. unfold hE3. boule 3 ((-5192296858534827628530496329220096))%bigZ. Qed.
Lemma mE3 : exists B TM K, 0<=B /\ 0<=K /\ maE cEn NEn TEn B TM K 11 3.
Proof. maill okE3 H. exists B,TM,K. split; auto. split; auto. destruct (H (hk 3) hb3) as [c [_ [t [l s]]]]. split. exact c. split. intro; exfalso; lia. split. exact t. split. exact l. exact s. Qed.
Lemma hb4 : Num.inb P_ Sc_ (hk 4) hE4. Proof. unfold hE4. boule 4 ((-1298074214633706907132624082305024))%bigZ. Qed.
Lemma mE4 : exists B TM K, 0<=B /\ 0<=K /\ maE cEn NEn TEn B TM K 11 4.
Proof. maill okE4 H. exists B,TM,K. split; auto. split; auto. destruct (H (hk 4) hb4) as [c [_ [t [l s]]]]. split. exact c. split. intro; exfalso; lia. split. exact t. split. exact l. exact s. Qed.
Lemma hb5 : Num.inb P_ Sc_ (hk 5) hE5. Proof. unfold hE5. boule 5 ((-324518553658426726783156020576256))%bigZ. Qed.
Lemma mE5 : exists B TM K, 0<=B /\ 0<=K /\ maE cEn NEn TEn B TM K 11 5.
Proof. maill okE5 H. exists B,TM,K. split; auto. split; auto. destruct (H (hk 5) hb5) as [c [_ [t [l s]]]]. split. exact c. split. intro; exfalso; lia. split. exact t. split. exact l. exact s. Qed.
Lemma hb6 : Num.inb P_ Sc_ (hk 6) hE6. Proof. unfold hE6. boule 6 ((-81129638414606681695789005144064))%bigZ. Qed.
Lemma mE6 : exists B TM K, 0<=B /\ 0<=K /\ maE cEn NEn TEn B TM K 11 6.
Proof. maill okE6 H. exists B,TM,K. split; auto. split; auto. destruct (H (hk 6) hb6) as [c [_ [t [l s]]]]. split. exact c. split. intro; exfalso; lia. split. exact t. split. exact l. exact s. Qed.
Lemma hb7 : Num.inb P_ Sc_ (hk 7) hE7. Proof. unfold hE7. boule 7 ((-20282409603651670423947251286016))%bigZ. Qed.
Lemma mE7 : exists B TM K, 0<=B /\ 0<=K /\ maE cEn NEn TEn B TM K 11 7.
Proof. maill okE7 H. exists B,TM,K. split; auto. split; auto. destruct (H (hk 7) hb7) as [c [_ [t [l s]]]]. split. exact c. split. intro; exfalso; lia. split. exact t. split. exact l. exact s. Qed.
Lemma hb8 : Num.inb P_ Sc_ (hk 8) hE8. Proof. unfold hE8. boule 8 ((-5070602400912917605986812821504))%bigZ. Qed.
Lemma mE8 : exists B TM K, 0<=B /\ 0<=K /\ maE cEn NEn TEn B TM K 11 8.
Proof. maill okE8 H. exists B,TM,K. split; auto. split; auto. destruct (H (hk 8) hb8) as [c [_ [t [l s]]]]. split. exact c. split. intro; exfalso; lia. split. exact t. split. exact l. exact s. Qed.
Lemma hb9 : Num.inb P_ Sc_ (hk 9) hE9. Proof. unfold hE9. boule 9 ((-1267650600228229401496703205376))%bigZ. Qed.
Lemma mE9 : exists B TM K, 0<=B /\ 0<=K /\ maE cEn NEn TEn B TM K 11 9.
Proof. maill okE9 H. exists B,TM,K. split; auto. split; auto. destruct (H (hk 9) hb9) as [c [_ [t [l s]]]]. split. exact c. split. intro; exfalso; lia. split. exact t. split. exact l. exact s. Qed.
Lemma hb10 : Num.inb P_ Sc_ (hk 10) hE10. Proof. unfold hE10. boule 10 ((-316912650057057350374175801344))%bigZ. Qed.
Lemma mE10 : exists B TM K, 0<=B /\ 0<=K /\ maE cEn NEn TEn B TM K 11 10.
Proof. maill okE10 H. exists B,TM,K. split; auto. split; auto. destruct (H (hk 10) hb10) as [c [_ [t [l s]]]]. split. exact c. split. intro; exfalso; lia. split. exact t. split. exact l. exact s. Qed.
Lemma hk_b k : (11<=k)%nat -> -/2^15<=hk k<0.
Proof. intro H. unfold hk. assert (4^11<=4^k) by (apply Rle_pow; [lra|exact H]). simpl (4^11) in H0. pose proof (pow_lt 4 k ltac:(lra)). split. apply Ropp_le_contravar. apply Rinv_le_contravar. lra. simpl (2^15). lra. apply Ropp_lt_gt_0_contravar. apply Rinv_0_lt_compat. lra. Qed.
Lemma hbt k : (11<=k)%nat -> Num.inb P_ Sc_ (hk k) hEt.
Proof. intro H. pose proof (hk_b k H) as [h1 h2]. unfold hEt. apply mk_ok; [exact D1|exact D2|]. rewrite un_124. repeat match goal with |- context [zz ?m] => let v := eval vm_compute in (zz m) in change (zz m) with v end. let w := eval vm_compute in (2^124)%Z in change (2^124)%Z with w. simpl (2^15) in h1. apply Rabs_le. split; lra. Qed.
Lemma zEt : zeros pEt pEt vEt = true. Proof. vm_compute. reflexivity. Qed.
Lemma pEn_t k : (11<=k)%nat -> pEn k = pEt. Proof. intro H. unfold pEn. apply nth_overflow. exact H. Qed.
Lemma vEn_t k : (11<=k)%nat -> vEn k = vEt. Proof. intro H. unfold vEn. apply nth_overflow. exact H. Qed.
Lemma mEt : exists B TM K, 0<=B /\ 0<=K /\ forall k, (11<=k)%nat -> maE cEn NEn TEn B TM K 11 k.
Proof. maill okEt H. exists B,TM,K. split; auto. split; auto. intros k Hk. destruct (H (hk k) (hbt k Hk)) as [c [z [t [l s]]]]. unfold maE,NEn,TEn,cEn. rewrite (pEn_t k Hk),(pEn_t (S k)) by lia. rewrite (vEn_t k Hk).
 split. exact c. split. intros _. split. apply (proj1 (zeros_ok P_ pEt pEt vEt zEt)). exact (z zEt). split. exact t. split. exact l. exact s. Qed.
Theorem atlasE : exists B TM K, 0<=B /\ 0<=TM /\ 0<=K /\ forall k, maE cEn NEn TEn B TM K 11 k.
Proof. destruct mEt as [Bt [Tt [Kt [bt [kt Ht]]]]]. destruct mE0 as [B0 [T0 [K0_ [b0 [k0 H0]]]]]. destruct mE1 as [B1 [T1 [K1_ [b1 [k1 H1]]]]]. destruct mE2 as [B2 [T2 [K2_ [b2 [k2 H2]]]]]. destruct mE3 as [B3 [T3 [K3_ [b3 [k3 H3]]]]]. destruct mE4 as [B4 [T4 [K4_ [b4 [k4 H4]]]]]. destruct mE5 as [B5 [T5 [K5_ [b5 [k5 H5]]]]]. destruct mE6 as [B6 [T6 [K6_ [b6 [k6 H6]]]]]. destruct mE7 as [B7 [T7 [K7_ [b7 [k7 H7]]]]]. destruct mE8 as [B8 [T8 [K8_ [b8 [k8 H8]]]]]. destruct mE9 as [B9 [T9 [K9_ [b9 [k9 H9]]]]]. destruct mE10 as [B10 [T10 [K10_ [b10 [k10 H10]]]]].
 pose proof (Rle_abs Tt) as rt. pose proof (Rabs_pos Tt) as pt. pose proof (Rle_abs T0) as r0. pose proof (Rabs_pos T0) as q0. pose proof (Rle_abs T1) as r1. pose proof (Rabs_pos T1) as q1. pose proof (Rle_abs T2) as r2. pose proof (Rabs_pos T2) as q2. pose proof (Rle_abs T3) as r3. pose proof (Rabs_pos T3) as q3. pose proof (Rle_abs T4) as r4. pose proof (Rabs_pos T4) as q4. pose proof (Rle_abs T5) as r5. pose proof (Rabs_pos T5) as q5. pose proof (Rle_abs T6) as r6. pose proof (Rabs_pos T6) as q6. pose proof (Rle_abs T7) as r7. pose proof (Rabs_pos T7) as q7. pose proof (Rle_abs T8) as r8. pose proof (Rabs_pos T8) as q8. pose proof (Rle_abs T9) as r9. pose proof (Rabs_pos T9) as q9. pose proof (Rle_abs T10) as r10. pose proof (Rabs_pos T10) as q10.
 exists (Bt+(B0+B1+B2+B3+B4+B5+B6+B7+B8+B9+B10)),(Rabs Tt+(Rabs T0+Rabs T1+Rabs T2+Rabs T3+Rabs T4+Rabs T5+Rabs T6+Rabs T7+Rabs T8+Rabs T9+Rabs T10)),(Kt+(K0_+K1_+K2_+K3_+K4_+K5_+K6_+K7_+K8_+K9_+K10_)). split. lra. split. lra. split. lra. intro k. destruct (Nat.le_gt_cases 11 k) as [L|L]. apply (maE_le _ _ Bt Tt Kt); try lra. now apply Ht.
 destruct k as [|k]; [apply (maE_le _ _ B0 T0 K0_); try lra; exact H0|]. destruct k as [|k]; [apply (maE_le _ _ B1 T1 K1_); try lra; exact H1|]. destruct k as [|k]; [apply (maE_le _ _ B2 T2 K2_); try lra; exact H2|]. destruct k as [|k]; [apply (maE_le _ _ B3 T3 K3_); try lra; exact H3|]. destruct k as [|k]; [apply (maE_le _ _ B4 T4 K4_); try lra; exact H4|]. destruct k as [|k]; [apply (maE_le _ _ B5 T5 K5_); try lra; exact H5|]. destruct k as [|k]; [apply (maE_le _ _ B6 T6 K6_); try lra; exact H6|]. destruct k as [|k]; [apply (maE_le _ _ B7 T7 K7_); try lra; exact H7|]. destruct k as [|k]; [apply (maE_le _ _ B8 T8 K8_); try lra; exact H8|]. destruct k as [|k]; [apply (maE_le _ _ B9 T9 K9_); try lra; exact H9|]. destruct k as [|k]; [apply (maE_le _ _ B10 T10 K10_); try lra; exact H10|]. exfalso; lia. Qed.
