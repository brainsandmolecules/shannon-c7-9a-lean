module

public import C9a.AggKernelCommon

@[expose] public section

namespace C9aShannon.AggKernel

open C9aShannon C9aShannon.FastLookup C9aShannon.JointData C9aShannon.GrammarData
open C9aShannon.AggIndexData

theorem vPowData_eq : ∀ d : Fin 70, b8Get3 0 vPowData d.val = vPow d.val := by
  decide +kernel

private def reqPolCheck (g : Nat) : Bool :=
  (List.range 3).all fun c => computeReqSumVecFast g c == reqSumVecAt g c

private theorem reqPolCheck_of_012 (g : Nat)
    (h0 : (computeReqSumVecFast g 0 == reqSumVecAt g 0) = true)
    (h1 : (computeReqSumVecFast g 1 == reqSumVecAt g 1) = true)
    (h2 : (computeReqSumVecFast g 2 == reqSumVecAt g 2) = true) :
    (List.range 1).all (fun i => reqPolCheck (i + g)) = true := by
  have hr1 : List.range 1 = [0] := rfl
  have hr3 : List.range 3 = [0, 1, 2] := rfl
  simp only [hr1, List.all_cons, List.all_nil, Nat.zero_add, reqPolCheck, hr3, h0, h1, h2, Bool.and_true]

private theorem reqGC_0_0 : (computeReqSumVecFast 0 0 == reqSumVecAt 0 0) = true := by decide +kernel
private theorem reqGC_0_1 : (computeReqSumVecFast 0 1 == reqSumVecAt 0 1) = true := by decide +kernel
private theorem reqGC_0_2 : (computeReqSumVecFast 0 2 == reqSumVecAt 0 2) = true := by decide +kernel
private theorem reqPol_0 : (List.range 1).all (fun i => reqPolCheck (i + 0)) = true := reqPolCheck_of_012 0 reqGC_0_0 reqGC_0_1 reqGC_0_2
private theorem reqGC_1_0 : (computeReqSumVecFast 1 0 == reqSumVecAt 1 0) = true := by decide +kernel
private theorem reqGC_1_1 : (computeReqSumVecFast 1 1 == reqSumVecAt 1 1) = true := by decide +kernel
private theorem reqGC_1_2 : (computeReqSumVecFast 1 2 == reqSumVecAt 1 2) = true := by decide +kernel
private theorem reqPol_1 : (List.range 1).all (fun i => reqPolCheck (i + 1)) = true := reqPolCheck_of_012 1 reqGC_1_0 reqGC_1_1 reqGC_1_2
private theorem reqGC_2_0 : (computeReqSumVecFast 2 0 == reqSumVecAt 2 0) = true := by decide +kernel
private theorem reqGC_2_1 : (computeReqSumVecFast 2 1 == reqSumVecAt 2 1) = true := by decide +kernel
private theorem reqGC_2_2 : (computeReqSumVecFast 2 2 == reqSumVecAt 2 2) = true := by decide +kernel
private theorem reqPol_2 : (List.range 1).all (fun i => reqPolCheck (i + 2)) = true := reqPolCheck_of_012 2 reqGC_2_0 reqGC_2_1 reqGC_2_2
private theorem reqGC_3_0 : (computeReqSumVecFast 3 0 == reqSumVecAt 3 0) = true := by decide +kernel
private theorem reqGC_3_1 : (computeReqSumVecFast 3 1 == reqSumVecAt 3 1) = true := by decide +kernel
private theorem reqGC_3_2 : (computeReqSumVecFast 3 2 == reqSumVecAt 3 2) = true := by decide +kernel
private theorem reqPol_3 : (List.range 1).all (fun i => reqPolCheck (i + 3)) = true := reqPolCheck_of_012 3 reqGC_3_0 reqGC_3_1 reqGC_3_2
private theorem reqGC_4_0 : (computeReqSumVecFast 4 0 == reqSumVecAt 4 0) = true := by decide +kernel
private theorem reqGC_4_1 : (computeReqSumVecFast 4 1 == reqSumVecAt 4 1) = true := by decide +kernel
private theorem reqGC_4_2 : (computeReqSumVecFast 4 2 == reqSumVecAt 4 2) = true := by decide +kernel
private theorem reqPol_4 : (List.range 1).all (fun i => reqPolCheck (i + 4)) = true := reqPolCheck_of_012 4 reqGC_4_0 reqGC_4_1 reqGC_4_2
private theorem reqGC_5_0 : (computeReqSumVecFast 5 0 == reqSumVecAt 5 0) = true := by decide +kernel
private theorem reqGC_5_1 : (computeReqSumVecFast 5 1 == reqSumVecAt 5 1) = true := by decide +kernel
private theorem reqGC_5_2 : (computeReqSumVecFast 5 2 == reqSumVecAt 5 2) = true := by decide +kernel
private theorem reqPol_5 : (List.range 1).all (fun i => reqPolCheck (i + 5)) = true := reqPolCheck_of_012 5 reqGC_5_0 reqGC_5_1 reqGC_5_2
private theorem reqGC_6_0 : (computeReqSumVecFast 6 0 == reqSumVecAt 6 0) = true := by decide +kernel
private theorem reqGC_6_1 : (computeReqSumVecFast 6 1 == reqSumVecAt 6 1) = true := by decide +kernel
private theorem reqGC_6_2 : (computeReqSumVecFast 6 2 == reqSumVecAt 6 2) = true := by decide +kernel
private theorem reqPol_6 : (List.range 1).all (fun i => reqPolCheck (i + 6)) = true := reqPolCheck_of_012 6 reqGC_6_0 reqGC_6_1 reqGC_6_2
private theorem reqGC_7_0 : (computeReqSumVecFast 7 0 == reqSumVecAt 7 0) = true := by decide +kernel
private theorem reqGC_7_1 : (computeReqSumVecFast 7 1 == reqSumVecAt 7 1) = true := by decide +kernel
private theorem reqGC_7_2 : (computeReqSumVecFast 7 2 == reqSumVecAt 7 2) = true := by decide +kernel
private theorem reqPol_7 : (List.range 1).all (fun i => reqPolCheck (i + 7)) = true := reqPolCheck_of_012 7 reqGC_7_0 reqGC_7_1 reqGC_7_2
private theorem reqGC_8_0 : (computeReqSumVecFast 8 0 == reqSumVecAt 8 0) = true := by decide +kernel
private theorem reqGC_8_1 : (computeReqSumVecFast 8 1 == reqSumVecAt 8 1) = true := by decide +kernel
private theorem reqGC_8_2 : (computeReqSumVecFast 8 2 == reqSumVecAt 8 2) = true := by decide +kernel
private theorem reqPol_8 : (List.range 1).all (fun i => reqPolCheck (i + 8)) = true := reqPolCheck_of_012 8 reqGC_8_0 reqGC_8_1 reqGC_8_2
private theorem reqGC_9_0 : (computeReqSumVecFast 9 0 == reqSumVecAt 9 0) = true := by decide +kernel
private theorem reqGC_9_1 : (computeReqSumVecFast 9 1 == reqSumVecAt 9 1) = true := by decide +kernel
private theorem reqGC_9_2 : (computeReqSumVecFast 9 2 == reqSumVecAt 9 2) = true := by decide +kernel
private theorem reqPol_9 : (List.range 1).all (fun i => reqPolCheck (i + 9)) = true := reqPolCheck_of_012 9 reqGC_9_0 reqGC_9_1 reqGC_9_2
private theorem reqGC_10_0 : (computeReqSumVecFast 10 0 == reqSumVecAt 10 0) = true := by decide +kernel
private theorem reqGC_10_1 : (computeReqSumVecFast 10 1 == reqSumVecAt 10 1) = true := by decide +kernel
private theorem reqGC_10_2 : (computeReqSumVecFast 10 2 == reqSumVecAt 10 2) = true := by decide +kernel
private theorem reqPol_10 : (List.range 1).all (fun i => reqPolCheck (i + 10)) = true := reqPolCheck_of_012 10 reqGC_10_0 reqGC_10_1 reqGC_10_2
private theorem reqGC_11_0 : (computeReqSumVecFast 11 0 == reqSumVecAt 11 0) = true := by decide +kernel
private theorem reqGC_11_1 : (computeReqSumVecFast 11 1 == reqSumVecAt 11 1) = true := by decide +kernel
private theorem reqGC_11_2 : (computeReqSumVecFast 11 2 == reqSumVecAt 11 2) = true := by decide +kernel
private theorem reqPol_11 : (List.range 1).all (fun i => reqPolCheck (i + 11)) = true := reqPolCheck_of_012 11 reqGC_11_0 reqGC_11_1 reqGC_11_2
private theorem reqGC_12_0 : (computeReqSumVecFast 12 0 == reqSumVecAt 12 0) = true := by decide +kernel
private theorem reqGC_12_1 : (computeReqSumVecFast 12 1 == reqSumVecAt 12 1) = true := by decide +kernel
private theorem reqGC_12_2 : (computeReqSumVecFast 12 2 == reqSumVecAt 12 2) = true := by decide +kernel
private theorem reqPol_12 : (List.range 1).all (fun i => reqPolCheck (i + 12)) = true := reqPolCheck_of_012 12 reqGC_12_0 reqGC_12_1 reqGC_12_2
private theorem reqGC_13_0 : (computeReqSumVecFast 13 0 == reqSumVecAt 13 0) = true := by decide +kernel
private theorem reqGC_13_1 : (computeReqSumVecFast 13 1 == reqSumVecAt 13 1) = true := by decide +kernel
private theorem reqGC_13_2 : (computeReqSumVecFast 13 2 == reqSumVecAt 13 2) = true := by decide +kernel
private theorem reqPol_13 : (List.range 1).all (fun i => reqPolCheck (i + 13)) = true := reqPolCheck_of_012 13 reqGC_13_0 reqGC_13_1 reqGC_13_2
private theorem reqGC_14_0 : (computeReqSumVecFast 14 0 == reqSumVecAt 14 0) = true := by decide +kernel
private theorem reqGC_14_1 : (computeReqSumVecFast 14 1 == reqSumVecAt 14 1) = true := by decide +kernel
private theorem reqGC_14_2 : (computeReqSumVecFast 14 2 == reqSumVecAt 14 2) = true := by decide +kernel
private theorem reqPol_14 : (List.range 1).all (fun i => reqPolCheck (i + 14)) = true := reqPolCheck_of_012 14 reqGC_14_0 reqGC_14_1 reqGC_14_2
private theorem reqGC_15_0 : (computeReqSumVecFast 15 0 == reqSumVecAt 15 0) = true := by decide +kernel
private theorem reqGC_15_1 : (computeReqSumVecFast 15 1 == reqSumVecAt 15 1) = true := by decide +kernel
private theorem reqGC_15_2 : (computeReqSumVecFast 15 2 == reqSumVecAt 15 2) = true := by decide +kernel
private theorem reqPol_15 : (List.range 1).all (fun i => reqPolCheck (i + 15)) = true := reqPolCheck_of_012 15 reqGC_15_0 reqGC_15_1 reqGC_15_2
private theorem reqGC_16_0 : (computeReqSumVecFast 16 0 == reqSumVecAt 16 0) = true := by decide +kernel
private theorem reqGC_16_1 : (computeReqSumVecFast 16 1 == reqSumVecAt 16 1) = true := by decide +kernel
private theorem reqGC_16_2 : (computeReqSumVecFast 16 2 == reqSumVecAt 16 2) = true := by decide +kernel
private theorem reqPol_16 : (List.range 1).all (fun i => reqPolCheck (i + 16)) = true := reqPolCheck_of_012 16 reqGC_16_0 reqGC_16_1 reqGC_16_2
private theorem reqGC_17_0 : (computeReqSumVecFast 17 0 == reqSumVecAt 17 0) = true := by decide +kernel
private theorem reqGC_17_1 : (computeReqSumVecFast 17 1 == reqSumVecAt 17 1) = true := by decide +kernel
private theorem reqGC_17_2 : (computeReqSumVecFast 17 2 == reqSumVecAt 17 2) = true := by decide +kernel
private theorem reqPol_17 : (List.range 1).all (fun i => reqPolCheck (i + 17)) = true := reqPolCheck_of_012 17 reqGC_17_0 reqGC_17_1 reqGC_17_2
private theorem reqGC_18_0 : (computeReqSumVecFast 18 0 == reqSumVecAt 18 0) = true := by decide +kernel
private theorem reqGC_18_1 : (computeReqSumVecFast 18 1 == reqSumVecAt 18 1) = true := by decide +kernel
private theorem reqGC_18_2 : (computeReqSumVecFast 18 2 == reqSumVecAt 18 2) = true := by decide +kernel
private theorem reqPol_18 : (List.range 1).all (fun i => reqPolCheck (i + 18)) = true := reqPolCheck_of_012 18 reqGC_18_0 reqGC_18_1 reqGC_18_2
private theorem reqGC_19_0 : (computeReqSumVecFast 19 0 == reqSumVecAt 19 0) = true := by decide +kernel
private theorem reqGC_19_1 : (computeReqSumVecFast 19 1 == reqSumVecAt 19 1) = true := by decide +kernel
private theorem reqGC_19_2 : (computeReqSumVecFast 19 2 == reqSumVecAt 19 2) = true := by decide +kernel
private theorem reqPol_19 : (List.range 1).all (fun i => reqPolCheck (i + 19)) = true := reqPolCheck_of_012 19 reqGC_19_0 reqGC_19_1 reqGC_19_2
private theorem reqGC_20_0 : (computeReqSumVecFast 20 0 == reqSumVecAt 20 0) = true := by decide +kernel
private theorem reqGC_20_1 : (computeReqSumVecFast 20 1 == reqSumVecAt 20 1) = true := by decide +kernel
private theorem reqGC_20_2 : (computeReqSumVecFast 20 2 == reqSumVecAt 20 2) = true := by decide +kernel
private theorem reqPol_20 : (List.range 1).all (fun i => reqPolCheck (i + 20)) = true := reqPolCheck_of_012 20 reqGC_20_0 reqGC_20_1 reqGC_20_2
private theorem reqGC_21_0 : (computeReqSumVecFast 21 0 == reqSumVecAt 21 0) = true := by decide +kernel
private theorem reqGC_21_1 : (computeReqSumVecFast 21 1 == reqSumVecAt 21 1) = true := by decide +kernel
private theorem reqGC_21_2 : (computeReqSumVecFast 21 2 == reqSumVecAt 21 2) = true := by decide +kernel
private theorem reqPol_21 : (List.range 1).all (fun i => reqPolCheck (i + 21)) = true := reqPolCheck_of_012 21 reqGC_21_0 reqGC_21_1 reqGC_21_2
private theorem reqGC_22_0 : (computeReqSumVecFast 22 0 == reqSumVecAt 22 0) = true := by decide +kernel
private theorem reqGC_22_1 : (computeReqSumVecFast 22 1 == reqSumVecAt 22 1) = true := by decide +kernel
private theorem reqGC_22_2 : (computeReqSumVecFast 22 2 == reqSumVecAt 22 2) = true := by decide +kernel
private theorem reqPol_22 : (List.range 1).all (fun i => reqPolCheck (i + 22)) = true := reqPolCheck_of_012 22 reqGC_22_0 reqGC_22_1 reqGC_22_2
private theorem reqGC_23_0 : (computeReqSumVecFast 23 0 == reqSumVecAt 23 0) = true := by decide +kernel
private theorem reqGC_23_1 : (computeReqSumVecFast 23 1 == reqSumVecAt 23 1) = true := by decide +kernel
private theorem reqGC_23_2 : (computeReqSumVecFast 23 2 == reqSumVecAt 23 2) = true := by decide +kernel
private theorem reqPol_23 : (List.range 1).all (fun i => reqPolCheck (i + 23)) = true := reqPolCheck_of_012 23 reqGC_23_0 reqGC_23_1 reqGC_23_2
private theorem reqGC_24_0 : (computeReqSumVecFast 24 0 == reqSumVecAt 24 0) = true := by decide +kernel
private theorem reqGC_24_1 : (computeReqSumVecFast 24 1 == reqSumVecAt 24 1) = true := by decide +kernel
private theorem reqGC_24_2 : (computeReqSumVecFast 24 2 == reqSumVecAt 24 2) = true := by decide +kernel
private theorem reqPol_24 : (List.range 1).all (fun i => reqPolCheck (i + 24)) = true := reqPolCheck_of_012 24 reqGC_24_0 reqGC_24_1 reqGC_24_2
private theorem reqGC_25_0 : (computeReqSumVecFast 25 0 == reqSumVecAt 25 0) = true := by decide +kernel
private theorem reqGC_25_1 : (computeReqSumVecFast 25 1 == reqSumVecAt 25 1) = true := by decide +kernel
private theorem reqGC_25_2 : (computeReqSumVecFast 25 2 == reqSumVecAt 25 2) = true := by decide +kernel
private theorem reqPol_25 : (List.range 1).all (fun i => reqPolCheck (i + 25)) = true := reqPolCheck_of_012 25 reqGC_25_0 reqGC_25_1 reqGC_25_2
private theorem reqGC_26_0 : (computeReqSumVecFast 26 0 == reqSumVecAt 26 0) = true := by decide +kernel
private theorem reqGC_26_1 : (computeReqSumVecFast 26 1 == reqSumVecAt 26 1) = true := by decide +kernel
private theorem reqGC_26_2 : (computeReqSumVecFast 26 2 == reqSumVecAt 26 2) = true := by decide +kernel
private theorem reqPol_26 : (List.range 1).all (fun i => reqPolCheck (i + 26)) = true := reqPolCheck_of_012 26 reqGC_26_0 reqGC_26_1 reqGC_26_2
private theorem reqGC_27_0 : (computeReqSumVecFast 27 0 == reqSumVecAt 27 0) = true := by decide +kernel
private theorem reqGC_27_1 : (computeReqSumVecFast 27 1 == reqSumVecAt 27 1) = true := by decide +kernel
private theorem reqGC_27_2 : (computeReqSumVecFast 27 2 == reqSumVecAt 27 2) = true := by decide +kernel
private theorem reqPol_27 : (List.range 1).all (fun i => reqPolCheck (i + 27)) = true := reqPolCheck_of_012 27 reqGC_27_0 reqGC_27_1 reqGC_27_2
private theorem reqGC_28_0 : (computeReqSumVecFast 28 0 == reqSumVecAt 28 0) = true := by decide +kernel
private theorem reqGC_28_1 : (computeReqSumVecFast 28 1 == reqSumVecAt 28 1) = true := by decide +kernel
private theorem reqGC_28_2 : (computeReqSumVecFast 28 2 == reqSumVecAt 28 2) = true := by decide +kernel
private theorem reqPol_28 : (List.range 1).all (fun i => reqPolCheck (i + 28)) = true := reqPolCheck_of_012 28 reqGC_28_0 reqGC_28_1 reqGC_28_2
private theorem reqGC_29_0 : (computeReqSumVecFast 29 0 == reqSumVecAt 29 0) = true := by decide +kernel
private theorem reqGC_29_1 : (computeReqSumVecFast 29 1 == reqSumVecAt 29 1) = true := by decide +kernel
private theorem reqGC_29_2 : (computeReqSumVecFast 29 2 == reqSumVecAt 29 2) = true := by decide +kernel
private theorem reqPol_29 : (List.range 1).all (fun i => reqPolCheck (i + 29)) = true := reqPolCheck_of_012 29 reqGC_29_0 reqGC_29_1 reqGC_29_2
private theorem reqGC_30_0 : (computeReqSumVecFast 30 0 == reqSumVecAt 30 0) = true := by decide +kernel
private theorem reqGC_30_1 : (computeReqSumVecFast 30 1 == reqSumVecAt 30 1) = true := by decide +kernel
private theorem reqGC_30_2 : (computeReqSumVecFast 30 2 == reqSumVecAt 30 2) = true := by decide +kernel
private theorem reqPol_30 : (List.range 1).all (fun i => reqPolCheck (i + 30)) = true := reqPolCheck_of_012 30 reqGC_30_0 reqGC_30_1 reqGC_30_2
private theorem reqGC_31_0 : (computeReqSumVecFast 31 0 == reqSumVecAt 31 0) = true := by decide +kernel
private theorem reqGC_31_1 : (computeReqSumVecFast 31 1 == reqSumVecAt 31 1) = true := by decide +kernel
private theorem reqGC_31_2 : (computeReqSumVecFast 31 2 == reqSumVecAt 31 2) = true := by decide +kernel
private theorem reqPol_31 : (List.range 1).all (fun i => reqPolCheck (i + 31)) = true := reqPolCheck_of_012 31 reqGC_31_0 reqGC_31_1 reqGC_31_2
private theorem reqGC_32_0 : (computeReqSumVecFast 32 0 == reqSumVecAt 32 0) = true := by decide +kernel
private theorem reqGC_32_1 : (computeReqSumVecFast 32 1 == reqSumVecAt 32 1) = true := by decide +kernel
private theorem reqGC_32_2 : (computeReqSumVecFast 32 2 == reqSumVecAt 32 2) = true := by decide +kernel
private theorem reqPol_32 : (List.range 1).all (fun i => reqPolCheck (i + 32)) = true := reqPolCheck_of_012 32 reqGC_32_0 reqGC_32_1 reqGC_32_2
private theorem reqGC_33_0 : (computeReqSumVecFast 33 0 == reqSumVecAt 33 0) = true := by decide +kernel
private theorem reqGC_33_1 : (computeReqSumVecFast 33 1 == reqSumVecAt 33 1) = true := by decide +kernel
private theorem reqGC_33_2 : (computeReqSumVecFast 33 2 == reqSumVecAt 33 2) = true := by decide +kernel
private theorem reqPol_33 : (List.range 1).all (fun i => reqPolCheck (i + 33)) = true := reqPolCheck_of_012 33 reqGC_33_0 reqGC_33_1 reqGC_33_2
private theorem reqGC_34_0 : (computeReqSumVecFast 34 0 == reqSumVecAt 34 0) = true := by decide +kernel
private theorem reqGC_34_1 : (computeReqSumVecFast 34 1 == reqSumVecAt 34 1) = true := by decide +kernel
private theorem reqGC_34_2 : (computeReqSumVecFast 34 2 == reqSumVecAt 34 2) = true := by decide +kernel
private theorem reqPol_34 : (List.range 1).all (fun i => reqPolCheck (i + 34)) = true := reqPolCheck_of_012 34 reqGC_34_0 reqGC_34_1 reqGC_34_2
private theorem reqGC_35_0 : (computeReqSumVecFast 35 0 == reqSumVecAt 35 0) = true := by decide +kernel
private theorem reqGC_35_1 : (computeReqSumVecFast 35 1 == reqSumVecAt 35 1) = true := by decide +kernel
private theorem reqGC_35_2 : (computeReqSumVecFast 35 2 == reqSumVecAt 35 2) = true := by decide +kernel
private theorem reqPol_35 : (List.range 1).all (fun i => reqPolCheck (i + 35)) = true := reqPolCheck_of_012 35 reqGC_35_0 reqGC_35_1 reqGC_35_2
private theorem reqGC_36_0 : (computeReqSumVecFast 36 0 == reqSumVecAt 36 0) = true := by decide +kernel
private theorem reqGC_36_1 : (computeReqSumVecFast 36 1 == reqSumVecAt 36 1) = true := by decide +kernel
private theorem reqGC_36_2 : (computeReqSumVecFast 36 2 == reqSumVecAt 36 2) = true := by decide +kernel
private theorem reqPol_36 : (List.range 1).all (fun i => reqPolCheck (i + 36)) = true := reqPolCheck_of_012 36 reqGC_36_0 reqGC_36_1 reqGC_36_2
private theorem reqGC_37_0 : (computeReqSumVecFast 37 0 == reqSumVecAt 37 0) = true := by decide +kernel
private theorem reqGC_37_1 : (computeReqSumVecFast 37 1 == reqSumVecAt 37 1) = true := by decide +kernel
private theorem reqGC_37_2 : (computeReqSumVecFast 37 2 == reqSumVecAt 37 2) = true := by decide +kernel
private theorem reqPol_37 : (List.range 1).all (fun i => reqPolCheck (i + 37)) = true := reqPolCheck_of_012 37 reqGC_37_0 reqGC_37_1 reqGC_37_2
private theorem reqGC_38_0 : (computeReqSumVecFast 38 0 == reqSumVecAt 38 0) = true := by decide +kernel
private theorem reqGC_38_1 : (computeReqSumVecFast 38 1 == reqSumVecAt 38 1) = true := by decide +kernel
private theorem reqGC_38_2 : (computeReqSumVecFast 38 2 == reqSumVecAt 38 2) = true := by decide +kernel
private theorem reqPol_38 : (List.range 1).all (fun i => reqPolCheck (i + 38)) = true := reqPolCheck_of_012 38 reqGC_38_0 reqGC_38_1 reqGC_38_2
private theorem reqGC_39_0 : (computeReqSumVecFast 39 0 == reqSumVecAt 39 0) = true := by decide +kernel
private theorem reqGC_39_1 : (computeReqSumVecFast 39 1 == reqSumVecAt 39 1) = true := by decide +kernel
private theorem reqGC_39_2 : (computeReqSumVecFast 39 2 == reqSumVecAt 39 2) = true := by decide +kernel
private theorem reqPol_39 : (List.range 1).all (fun i => reqPolCheck (i + 39)) = true := reqPolCheck_of_012 39 reqGC_39_0 reqGC_39_1 reqGC_39_2
private theorem reqGC_40_0 : (computeReqSumVecFast 40 0 == reqSumVecAt 40 0) = true := by decide +kernel
private theorem reqGC_40_1 : (computeReqSumVecFast 40 1 == reqSumVecAt 40 1) = true := by decide +kernel
private theorem reqGC_40_2 : (computeReqSumVecFast 40 2 == reqSumVecAt 40 2) = true := by decide +kernel
private theorem reqPol_40 : (List.range 1).all (fun i => reqPolCheck (i + 40)) = true := reqPolCheck_of_012 40 reqGC_40_0 reqGC_40_1 reqGC_40_2
private theorem reqGC_41_0 : (computeReqSumVecFast 41 0 == reqSumVecAt 41 0) = true := by decide +kernel
private theorem reqGC_41_1 : (computeReqSumVecFast 41 1 == reqSumVecAt 41 1) = true := by decide +kernel
private theorem reqGC_41_2 : (computeReqSumVecFast 41 2 == reqSumVecAt 41 2) = true := by decide +kernel
private theorem reqPol_41 : (List.range 1).all (fun i => reqPolCheck (i + 41)) = true := reqPolCheck_of_012 41 reqGC_41_0 reqGC_41_1 reqGC_41_2
private theorem reqGC_42_0 : (computeReqSumVecFast 42 0 == reqSumVecAt 42 0) = true := by decide +kernel
private theorem reqGC_42_1 : (computeReqSumVecFast 42 1 == reqSumVecAt 42 1) = true := by decide +kernel
private theorem reqGC_42_2 : (computeReqSumVecFast 42 2 == reqSumVecAt 42 2) = true := by decide +kernel
private theorem reqPol_42 : (List.range 1).all (fun i => reqPolCheck (i + 42)) = true := reqPolCheck_of_012 42 reqGC_42_0 reqGC_42_1 reqGC_42_2
private theorem reqGC_43_0 : (computeReqSumVecFast 43 0 == reqSumVecAt 43 0) = true := by decide +kernel
private theorem reqGC_43_1 : (computeReqSumVecFast 43 1 == reqSumVecAt 43 1) = true := by decide +kernel
private theorem reqGC_43_2 : (computeReqSumVecFast 43 2 == reqSumVecAt 43 2) = true := by decide +kernel
private theorem reqPol_43 : (List.range 1).all (fun i => reqPolCheck (i + 43)) = true := reqPolCheck_of_012 43 reqGC_43_0 reqGC_43_1 reqGC_43_2
private theorem reqGC_44_0 : (computeReqSumVecFast 44 0 == reqSumVecAt 44 0) = true := by decide +kernel
private theorem reqGC_44_1 : (computeReqSumVecFast 44 1 == reqSumVecAt 44 1) = true := by decide +kernel
private theorem reqGC_44_2 : (computeReqSumVecFast 44 2 == reqSumVecAt 44 2) = true := by decide +kernel
private theorem reqPol_44 : (List.range 1).all (fun i => reqPolCheck (i + 44)) = true := reqPolCheck_of_012 44 reqGC_44_0 reqGC_44_1 reqGC_44_2
private theorem reqGC_45_0 : (computeReqSumVecFast 45 0 == reqSumVecAt 45 0) = true := by decide +kernel
private theorem reqGC_45_1 : (computeReqSumVecFast 45 1 == reqSumVecAt 45 1) = true := by decide +kernel
private theorem reqGC_45_2 : (computeReqSumVecFast 45 2 == reqSumVecAt 45 2) = true := by decide +kernel
private theorem reqPol_45 : (List.range 1).all (fun i => reqPolCheck (i + 45)) = true := reqPolCheck_of_012 45 reqGC_45_0 reqGC_45_1 reqGC_45_2
private theorem reqGC_46_0 : (computeReqSumVecFast 46 0 == reqSumVecAt 46 0) = true := by decide +kernel
private theorem reqGC_46_1 : (computeReqSumVecFast 46 1 == reqSumVecAt 46 1) = true := by decide +kernel
private theorem reqGC_46_2 : (computeReqSumVecFast 46 2 == reqSumVecAt 46 2) = true := by decide +kernel
private theorem reqPol_46 : (List.range 1).all (fun i => reqPolCheck (i + 46)) = true := reqPolCheck_of_012 46 reqGC_46_0 reqGC_46_1 reqGC_46_2
private theorem reqGC_47_0 : (computeReqSumVecFast 47 0 == reqSumVecAt 47 0) = true := by decide +kernel
private theorem reqGC_47_1 : (computeReqSumVecFast 47 1 == reqSumVecAt 47 1) = true := by decide +kernel
private theorem reqGC_47_2 : (computeReqSumVecFast 47 2 == reqSumVecAt 47 2) = true := by decide +kernel
private theorem reqPol_47 : (List.range 1).all (fun i => reqPolCheck (i + 47)) = true := reqPolCheck_of_012 47 reqGC_47_0 reqGC_47_1 reqGC_47_2
private theorem reqGC_48_0 : (computeReqSumVecFast 48 0 == reqSumVecAt 48 0) = true := by decide +kernel
private theorem reqGC_48_1 : (computeReqSumVecFast 48 1 == reqSumVecAt 48 1) = true := by decide +kernel
private theorem reqGC_48_2 : (computeReqSumVecFast 48 2 == reqSumVecAt 48 2) = true := by decide +kernel
private theorem reqPol_48 : (List.range 1).all (fun i => reqPolCheck (i + 48)) = true := reqPolCheck_of_012 48 reqGC_48_0 reqGC_48_1 reqGC_48_2
private theorem reqGC_49_0 : (computeReqSumVecFast 49 0 == reqSumVecAt 49 0) = true := by decide +kernel
private theorem reqGC_49_1 : (computeReqSumVecFast 49 1 == reqSumVecAt 49 1) = true := by decide +kernel
private theorem reqGC_49_2 : (computeReqSumVecFast 49 2 == reqSumVecAt 49 2) = true := by decide +kernel
private theorem reqPol_49 : (List.range 1).all (fun i => reqPolCheck (i + 49)) = true := reqPolCheck_of_012 49 reqGC_49_0 reqGC_49_1 reqGC_49_2
private theorem reqGC_50_0 : (computeReqSumVecFast 50 0 == reqSumVecAt 50 0) = true := by decide +kernel
private theorem reqGC_50_1 : (computeReqSumVecFast 50 1 == reqSumVecAt 50 1) = true := by decide +kernel
private theorem reqGC_50_2 : (computeReqSumVecFast 50 2 == reqSumVecAt 50 2) = true := by decide +kernel
private theorem reqPol_50 : (List.range 1).all (fun i => reqPolCheck (i + 50)) = true := reqPolCheck_of_012 50 reqGC_50_0 reqGC_50_1 reqGC_50_2
private theorem reqGC_51_0 : (computeReqSumVecFast 51 0 == reqSumVecAt 51 0) = true := by decide +kernel
private theorem reqGC_51_1 : (computeReqSumVecFast 51 1 == reqSumVecAt 51 1) = true := by decide +kernel
private theorem reqGC_51_2 : (computeReqSumVecFast 51 2 == reqSumVecAt 51 2) = true := by decide +kernel
private theorem reqPol_51 : (List.range 1).all (fun i => reqPolCheck (i + 51)) = true := reqPolCheck_of_012 51 reqGC_51_0 reqGC_51_1 reqGC_51_2
private theorem reqGC_52_0 : (computeReqSumVecFast 52 0 == reqSumVecAt 52 0) = true := by decide +kernel
private theorem reqGC_52_1 : (computeReqSumVecFast 52 1 == reqSumVecAt 52 1) = true := by decide +kernel
private theorem reqGC_52_2 : (computeReqSumVecFast 52 2 == reqSumVecAt 52 2) = true := by decide +kernel
private theorem reqPol_52 : (List.range 1).all (fun i => reqPolCheck (i + 52)) = true := reqPolCheck_of_012 52 reqGC_52_0 reqGC_52_1 reqGC_52_2
private theorem reqGC_53_0 : (computeReqSumVecFast 53 0 == reqSumVecAt 53 0) = true := by decide +kernel
private theorem reqGC_53_1 : (computeReqSumVecFast 53 1 == reqSumVecAt 53 1) = true := by decide +kernel
private theorem reqGC_53_2 : (computeReqSumVecFast 53 2 == reqSumVecAt 53 2) = true := by decide +kernel
private theorem reqPol_53 : (List.range 1).all (fun i => reqPolCheck (i + 53)) = true := reqPolCheck_of_012 53 reqGC_53_0 reqGC_53_1 reqGC_53_2
private theorem reqGC_54_0 : (computeReqSumVecFast 54 0 == reqSumVecAt 54 0) = true := by decide +kernel
private theorem reqGC_54_1 : (computeReqSumVecFast 54 1 == reqSumVecAt 54 1) = true := by decide +kernel
private theorem reqGC_54_2 : (computeReqSumVecFast 54 2 == reqSumVecAt 54 2) = true := by decide +kernel
private theorem reqPol_54 : (List.range 1).all (fun i => reqPolCheck (i + 54)) = true := reqPolCheck_of_012 54 reqGC_54_0 reqGC_54_1 reqGC_54_2
private theorem reqGC_55_0 : (computeReqSumVecFast 55 0 == reqSumVecAt 55 0) = true := by decide +kernel
private theorem reqGC_55_1 : (computeReqSumVecFast 55 1 == reqSumVecAt 55 1) = true := by decide +kernel
private theorem reqGC_55_2 : (computeReqSumVecFast 55 2 == reqSumVecAt 55 2) = true := by decide +kernel
private theorem reqPol_55 : (List.range 1).all (fun i => reqPolCheck (i + 55)) = true := reqPolCheck_of_012 55 reqGC_55_0 reqGC_55_1 reqGC_55_2
private theorem reqGC_56_0 : (computeReqSumVecFast 56 0 == reqSumVecAt 56 0) = true := by decide +kernel
private theorem reqGC_56_1 : (computeReqSumVecFast 56 1 == reqSumVecAt 56 1) = true := by decide +kernel
private theorem reqGC_56_2 : (computeReqSumVecFast 56 2 == reqSumVecAt 56 2) = true := by decide +kernel
private theorem reqPol_56 : (List.range 1).all (fun i => reqPolCheck (i + 56)) = true := reqPolCheck_of_012 56 reqGC_56_0 reqGC_56_1 reqGC_56_2
private theorem reqGC_57_0 : (computeReqSumVecFast 57 0 == reqSumVecAt 57 0) = true := by decide +kernel
private theorem reqGC_57_1 : (computeReqSumVecFast 57 1 == reqSumVecAt 57 1) = true := by decide +kernel
private theorem reqGC_57_2 : (computeReqSumVecFast 57 2 == reqSumVecAt 57 2) = true := by decide +kernel
private theorem reqPol_57 : (List.range 1).all (fun i => reqPolCheck (i + 57)) = true := reqPolCheck_of_012 57 reqGC_57_0 reqGC_57_1 reqGC_57_2
private theorem reqGC_58_0 : (computeReqSumVecFast 58 0 == reqSumVecAt 58 0) = true := by decide +kernel
private theorem reqGC_58_1 : (computeReqSumVecFast 58 1 == reqSumVecAt 58 1) = true := by decide +kernel
private theorem reqGC_58_2 : (computeReqSumVecFast 58 2 == reqSumVecAt 58 2) = true := by decide +kernel
private theorem reqPol_58 : (List.range 1).all (fun i => reqPolCheck (i + 58)) = true := reqPolCheck_of_012 58 reqGC_58_0 reqGC_58_1 reqGC_58_2
private theorem reqGC_59_0 : (computeReqSumVecFast 59 0 == reqSumVecAt 59 0) = true := by decide +kernel
private theorem reqGC_59_1 : (computeReqSumVecFast 59 1 == reqSumVecAt 59 1) = true := by decide +kernel
private theorem reqGC_59_2 : (computeReqSumVecFast 59 2 == reqSumVecAt 59 2) = true := by decide +kernel
private theorem reqPol_59 : (List.range 1).all (fun i => reqPolCheck (i + 59)) = true := reqPolCheck_of_012 59 reqGC_59_0 reqGC_59_1 reqGC_59_2

theorem reqSumVec_ok_0 :
    (List.range 30).all (fun g => (List.range 3).all fun c => computeReqSumVecFast g c == reqSumVecAt g c) = true := by
  have h0_1_3 : (List.range 2).all (fun i => reqPolCheck (i + 1)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 1)) 1 1 reqPol_1 ?_
    simpa [Nat.add_assoc] using reqPol_2
  have h0_0_3 : (List.range 3).all (fun i => reqPolCheck (i + 0)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 0)) 1 2 reqPol_0 ?_
    simpa [Nat.add_assoc] using h0_1_3
  have h0_3_5 : (List.range 2).all (fun i => reqPolCheck (i + 3)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 3)) 1 1 reqPol_3 ?_
    simpa [Nat.add_assoc] using reqPol_4
  have h0_5_7 : (List.range 2).all (fun i => reqPolCheck (i + 5)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 5)) 1 1 reqPol_5 ?_
    simpa [Nat.add_assoc] using reqPol_6
  have h0_3_7 : (List.range 4).all (fun i => reqPolCheck (i + 3)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 3)) 2 2 h0_3_5 ?_
    simpa [Nat.add_assoc] using h0_5_7
  have h0_0_7 : (List.range 7).all (fun i => reqPolCheck (i + 0)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 0)) 3 4 h0_0_3 ?_
    simpa [Nat.add_assoc] using h0_3_7
  have h0_7_9 : (List.range 2).all (fun i => reqPolCheck (i + 7)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 7)) 1 1 reqPol_7 ?_
    simpa [Nat.add_assoc] using reqPol_8
  have h0_9_11 : (List.range 2).all (fun i => reqPolCheck (i + 9)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 9)) 1 1 reqPol_9 ?_
    simpa [Nat.add_assoc] using reqPol_10
  have h0_7_11 : (List.range 4).all (fun i => reqPolCheck (i + 7)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 7)) 2 2 h0_7_9 ?_
    simpa [Nat.add_assoc] using h0_9_11
  have h0_11_13 : (List.range 2).all (fun i => reqPolCheck (i + 11)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 11)) 1 1 reqPol_11 ?_
    simpa [Nat.add_assoc] using reqPol_12
  have h0_13_15 : (List.range 2).all (fun i => reqPolCheck (i + 13)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 13)) 1 1 reqPol_13 ?_
    simpa [Nat.add_assoc] using reqPol_14
  have h0_11_15 : (List.range 4).all (fun i => reqPolCheck (i + 11)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 11)) 2 2 h0_11_13 ?_
    simpa [Nat.add_assoc] using h0_13_15
  have h0_7_15 : (List.range 8).all (fun i => reqPolCheck (i + 7)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 7)) 4 4 h0_7_11 ?_
    simpa [Nat.add_assoc] using h0_11_15
  have h0_0_15 : (List.range 15).all (fun i => reqPolCheck (i + 0)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 0)) 7 8 h0_0_7 ?_
    simpa [Nat.add_assoc] using h0_7_15
  have h0_16_18 : (List.range 2).all (fun i => reqPolCheck (i + 16)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 16)) 1 1 reqPol_16 ?_
    simpa [Nat.add_assoc] using reqPol_17
  have h0_15_18 : (List.range 3).all (fun i => reqPolCheck (i + 15)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 15)) 1 2 reqPol_15 ?_
    simpa [Nat.add_assoc] using h0_16_18
  have h0_18_20 : (List.range 2).all (fun i => reqPolCheck (i + 18)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 18)) 1 1 reqPol_18 ?_
    simpa [Nat.add_assoc] using reqPol_19
  have h0_20_22 : (List.range 2).all (fun i => reqPolCheck (i + 20)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 20)) 1 1 reqPol_20 ?_
    simpa [Nat.add_assoc] using reqPol_21
  have h0_18_22 : (List.range 4).all (fun i => reqPolCheck (i + 18)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 18)) 2 2 h0_18_20 ?_
    simpa [Nat.add_assoc] using h0_20_22
  have h0_15_22 : (List.range 7).all (fun i => reqPolCheck (i + 15)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 15)) 3 4 h0_15_18 ?_
    simpa [Nat.add_assoc] using h0_18_22
  have h0_22_24 : (List.range 2).all (fun i => reqPolCheck (i + 22)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 22)) 1 1 reqPol_22 ?_
    simpa [Nat.add_assoc] using reqPol_23
  have h0_24_26 : (List.range 2).all (fun i => reqPolCheck (i + 24)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 24)) 1 1 reqPol_24 ?_
    simpa [Nat.add_assoc] using reqPol_25
  have h0_22_26 : (List.range 4).all (fun i => reqPolCheck (i + 22)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 22)) 2 2 h0_22_24 ?_
    simpa [Nat.add_assoc] using h0_24_26
  have h0_26_28 : (List.range 2).all (fun i => reqPolCheck (i + 26)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 26)) 1 1 reqPol_26 ?_
    simpa [Nat.add_assoc] using reqPol_27
  have h0_28_30 : (List.range 2).all (fun i => reqPolCheck (i + 28)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 28)) 1 1 reqPol_28 ?_
    simpa [Nat.add_assoc] using reqPol_29
  have h0_26_30 : (List.range 4).all (fun i => reqPolCheck (i + 26)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 26)) 2 2 h0_26_28 ?_
    simpa [Nat.add_assoc] using h0_28_30
  have h0_22_30 : (List.range 8).all (fun i => reqPolCheck (i + 22)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 22)) 4 4 h0_22_26 ?_
    simpa [Nat.add_assoc] using h0_26_30
  have h0_15_30 : (List.range 15).all (fun i => reqPolCheck (i + 15)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 15)) 7 8 h0_15_22 ?_
    simpa [Nat.add_assoc] using h0_22_30
  have h0_0_30 : (List.range 30).all (fun i => reqPolCheck (i + 0)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 0)) 15 15 h0_0_15 ?_
    simpa [Nat.add_assoc] using h0_15_30
  simpa [reqPolCheck] using h0_0_30

theorem reqSumVec_ok_1 :
    (List.range 30).all (fun i => let g := i + 30; (List.range 3).all fun c => computeReqSumVecFast g c == reqSumVecAt g c) = true := by
  have h1_31_33 : (List.range 2).all (fun i => reqPolCheck (i + 31)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 31)) 1 1 reqPol_31 ?_
    simpa [Nat.add_assoc] using reqPol_32
  have h1_30_33 : (List.range 3).all (fun i => reqPolCheck (i + 30)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 30)) 1 2 reqPol_30 ?_
    simpa [Nat.add_assoc] using h1_31_33
  have h1_33_35 : (List.range 2).all (fun i => reqPolCheck (i + 33)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 33)) 1 1 reqPol_33 ?_
    simpa [Nat.add_assoc] using reqPol_34
  have h1_35_37 : (List.range 2).all (fun i => reqPolCheck (i + 35)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 35)) 1 1 reqPol_35 ?_
    simpa [Nat.add_assoc] using reqPol_36
  have h1_33_37 : (List.range 4).all (fun i => reqPolCheck (i + 33)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 33)) 2 2 h1_33_35 ?_
    simpa [Nat.add_assoc] using h1_35_37
  have h1_30_37 : (List.range 7).all (fun i => reqPolCheck (i + 30)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 30)) 3 4 h1_30_33 ?_
    simpa [Nat.add_assoc] using h1_33_37
  have h1_37_39 : (List.range 2).all (fun i => reqPolCheck (i + 37)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 37)) 1 1 reqPol_37 ?_
    simpa [Nat.add_assoc] using reqPol_38
  have h1_39_41 : (List.range 2).all (fun i => reqPolCheck (i + 39)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 39)) 1 1 reqPol_39 ?_
    simpa [Nat.add_assoc] using reqPol_40
  have h1_37_41 : (List.range 4).all (fun i => reqPolCheck (i + 37)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 37)) 2 2 h1_37_39 ?_
    simpa [Nat.add_assoc] using h1_39_41
  have h1_41_43 : (List.range 2).all (fun i => reqPolCheck (i + 41)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 41)) 1 1 reqPol_41 ?_
    simpa [Nat.add_assoc] using reqPol_42
  have h1_43_45 : (List.range 2).all (fun i => reqPolCheck (i + 43)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 43)) 1 1 reqPol_43 ?_
    simpa [Nat.add_assoc] using reqPol_44
  have h1_41_45 : (List.range 4).all (fun i => reqPolCheck (i + 41)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 41)) 2 2 h1_41_43 ?_
    simpa [Nat.add_assoc] using h1_43_45
  have h1_37_45 : (List.range 8).all (fun i => reqPolCheck (i + 37)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 37)) 4 4 h1_37_41 ?_
    simpa [Nat.add_assoc] using h1_41_45
  have h1_30_45 : (List.range 15).all (fun i => reqPolCheck (i + 30)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 30)) 7 8 h1_30_37 ?_
    simpa [Nat.add_assoc] using h1_37_45
  have h1_46_48 : (List.range 2).all (fun i => reqPolCheck (i + 46)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 46)) 1 1 reqPol_46 ?_
    simpa [Nat.add_assoc] using reqPol_47
  have h1_45_48 : (List.range 3).all (fun i => reqPolCheck (i + 45)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 45)) 1 2 reqPol_45 ?_
    simpa [Nat.add_assoc] using h1_46_48
  have h1_48_50 : (List.range 2).all (fun i => reqPolCheck (i + 48)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 48)) 1 1 reqPol_48 ?_
    simpa [Nat.add_assoc] using reqPol_49
  have h1_50_52 : (List.range 2).all (fun i => reqPolCheck (i + 50)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 50)) 1 1 reqPol_50 ?_
    simpa [Nat.add_assoc] using reqPol_51
  have h1_48_52 : (List.range 4).all (fun i => reqPolCheck (i + 48)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 48)) 2 2 h1_48_50 ?_
    simpa [Nat.add_assoc] using h1_50_52
  have h1_45_52 : (List.range 7).all (fun i => reqPolCheck (i + 45)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 45)) 3 4 h1_45_48 ?_
    simpa [Nat.add_assoc] using h1_48_52
  have h1_52_54 : (List.range 2).all (fun i => reqPolCheck (i + 52)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 52)) 1 1 reqPol_52 ?_
    simpa [Nat.add_assoc] using reqPol_53
  have h1_54_56 : (List.range 2).all (fun i => reqPolCheck (i + 54)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 54)) 1 1 reqPol_54 ?_
    simpa [Nat.add_assoc] using reqPol_55
  have h1_52_56 : (List.range 4).all (fun i => reqPolCheck (i + 52)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 52)) 2 2 h1_52_54 ?_
    simpa [Nat.add_assoc] using h1_54_56
  have h1_56_58 : (List.range 2).all (fun i => reqPolCheck (i + 56)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 56)) 1 1 reqPol_56 ?_
    simpa [Nat.add_assoc] using reqPol_57
  have h1_58_60 : (List.range 2).all (fun i => reqPolCheck (i + 58)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 58)) 1 1 reqPol_58 ?_
    simpa [Nat.add_assoc] using reqPol_59
  have h1_56_60 : (List.range 4).all (fun i => reqPolCheck (i + 56)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 56)) 2 2 h1_56_58 ?_
    simpa [Nat.add_assoc] using h1_58_60
  have h1_52_60 : (List.range 8).all (fun i => reqPolCheck (i + 52)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 52)) 4 4 h1_52_56 ?_
    simpa [Nat.add_assoc] using h1_56_60
  have h1_45_60 : (List.range 15).all (fun i => reqPolCheck (i + 45)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 45)) 7 8 h1_45_52 ?_
    simpa [Nat.add_assoc] using h1_52_60
  have h1_30_60 : (List.range 30).all (fun i => reqPolCheck (i + 30)) = true := by
    refine list_all_range_split (fun i => reqPolCheck (i + 30)) 15 15 h1_30_45 ?_
    simpa [Nat.add_assoc] using h1_45_60
  simpa [reqPolCheck] using h1_30_60

theorem reqSumVec_ok_2 :
    (List.range 30).all (fun i => let g := i + 60; (List.range 3).all fun c => computeReqSumVecFast g c == reqSumVecAt g c) = true := by
  decide +kernel

theorem reqSumVec_ok_3 :
    (List.range 30).all (fun i => let g := i + 90; (List.range 3).all fun c => computeReqSumVecFast g c == reqSumVecAt g c) = true := by
  decide +kernel

theorem reqSumVec_ok_4 :
    (List.range 30).all (fun i => let g := i + 120; (List.range 3).all fun c => computeReqSumVecFast g c == reqSumVecAt g c) = true := by
  decide +kernel

theorem rightBlockVec_ok_0 : rightBlockVec vPowData 0 = rightBlockVecData 0 := by decide +kernel
theorem rightBlockVec_ok_1 : rightBlockVec vPowData 1 = rightBlockVecData 1 := by decide +kernel
theorem rightBlockVec_ok_2 : rightBlockVec vPowData 2 = rightBlockVecData 2 := by decide +kernel
theorem rightBlockVec_ok_3 : rightBlockVec vPowData 3 = rightBlockVecData 3 := by decide +kernel
theorem rightBlockVec_ok_4 : rightBlockVec vPowData 4 = rightBlockVecData 4 := by decide +kernel

theorem xVec_pos_ok :
    (C9a.Bilateral.xVec.size == 72) &&
    (List.range 72).all (fun i => decide (0 < C9a.Bilateral.xVec[i]!)) = true := by
  decide +kernel

theorem G6_eq_G_pow_6 : C9a.Bilateral.G6 = c9aG ^ 6 := by decide +kernel

theorem certDemandArr_size_eq : C9a.Bilateral.certDemandArr.size = 72 := by decide +kernel

theorem listingRows_needs_len_ok :
    C9a.Bilateral.allListingRows.all (fun r => r.needs.length == 72) = true := by
  decide +kernel

theorem statePoly_deg_lt_45 :
    (List.range numStates).all (fun s => (statePolyAt s).all fun x => decide (x.1 < 45)) = true := by
  decide +kernel

theorem jointShapes_size_eq : jointShapes.size = numJointShapes := by decide +kernel

theorem leftBins_len_le_4096 :
    (List.range 5).all (fun bp => decide ((allLeftBins[bp]!).length ≤ 4096)) = true := by
  decide +kernel

theorem bucket_sigs_ok : checkBucketSigs = true := by decide +kernel

end C9aShannon.AggKernel
