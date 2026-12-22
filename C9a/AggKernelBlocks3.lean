module

public import C9a.AggKernelCommon

@[expose] public section

namespace C9aShannon.AggKernel

open C9aShannon.AggData C9aShannon.BlocksData C9aShannon.AggIndexData

private theorem metaL_ok_3 : checkLeftBlockMeta 3 = true := by decide +kernel
private theorem metaR_ok_3 : checkRightBlockMeta 3 = true := by decide +kernel

private theorem lbins_ok_3_0_a : (_leftBins3_c0.take 12).all (checkLeftBin (allLeftBlockRows[3]!).size (leftRowRawT 3) statePackT) = true := by decide +kernel
private theorem lbins_ok_3_0_b : (_leftBins3_c0.drop 12).all (checkLeftBin (allLeftBlockRows[3]!).size (leftRowRawT 3) statePackT) = true := by decide +kernel
private theorem lbins_ok_3_0 : _leftBins3_c0.all (checkLeftBin (allLeftBlockRows[3]!).size (leftRowRawT 3) statePackT) = true := by
  rw [← List.take_append_drop 12 _leftBins3_c0, List.all_append, lbins_ok_3_0_a, lbins_ok_3_0_b]; rfl
private theorem lbins_ok_3_1_a : (_leftBins3_c1.take 12).all (checkLeftBin (allLeftBlockRows[3]!).size (leftRowRawT 3) statePackT) = true := by decide +kernel
private theorem lbins_ok_3_1_b : (_leftBins3_c1.drop 12).all (checkLeftBin (allLeftBlockRows[3]!).size (leftRowRawT 3) statePackT) = true := by decide +kernel
private theorem lbins_ok_3_1 : _leftBins3_c1.all (checkLeftBin (allLeftBlockRows[3]!).size (leftRowRawT 3) statePackT) = true := by
  rw [← List.take_append_drop 12 _leftBins3_c1, List.all_append, lbins_ok_3_1_a, lbins_ok_3_1_b]; rfl
private theorem lbins_ok_3_2_a : (_leftBins3_c2.take 12).all (checkLeftBin (allLeftBlockRows[3]!).size (leftRowRawT 3) statePackT) = true := by decide +kernel
private theorem lbins_ok_3_2_b : (_leftBins3_c2.drop 12).all (checkLeftBin (allLeftBlockRows[3]!).size (leftRowRawT 3) statePackT) = true := by decide +kernel
private theorem lbins_ok_3_2 : _leftBins3_c2.all (checkLeftBin (allLeftBlockRows[3]!).size (leftRowRawT 3) statePackT) = true := by
  rw [← List.take_append_drop 12 _leftBins3_c2, List.all_append, lbins_ok_3_2_a, lbins_ok_3_2_b]; rfl
private theorem lbins_ok_3_3 : _leftBins3_c3.all (checkLeftBin (allLeftBlockRows[3]!).size (leftRowRawT 3) statePackT) = true := by decide +kernel
private theorem lbins_ok_3_4 : _leftBins3_c4.all (checkLeftBin (allLeftBlockRows[3]!).size (leftRowRawT 3) statePackT) = true := by decide +kernel
private theorem lbins_ok_3_5 : _leftBins3_c5.all (checkLeftBin (allLeftBlockRows[3]!).size (leftRowRawT 3) statePackT) = true := by decide +kernel
private theorem lbins_ok_3_6 : _leftBins3_c6.all (checkLeftBin (allLeftBlockRows[3]!).size (leftRowRawT 3) statePackT) = true := by decide +kernel
private theorem lbins_ok_3_7 : _leftBins3_c7.all (checkLeftBin (allLeftBlockRows[3]!).size (leftRowRawT 3) statePackT) = true := by decide +kernel
private theorem lbins_ok_3_8 : _leftBins3_c8.all (checkLeftBin (allLeftBlockRows[3]!).size (leftRowRawT 3) statePackT) = true := by decide +kernel
private theorem lbins_ok_3_9 : _leftBins3_c9.all (checkLeftBin (allLeftBlockRows[3]!).size (leftRowRawT 3) statePackT) = true := by decide +kernel
private theorem lbins_ok_3_10 : _leftBins3_c10.all (checkLeftBin (allLeftBlockRows[3]!).size (leftRowRawT 3) statePackT) = true := by decide +kernel
private theorem lbins_ok_3_11 : _leftBins3_c11.all (checkLeftBin (allLeftBlockRows[3]!).size (leftRowRawT 3) statePackT) = true := by decide +kernel
private theorem lbins_ok_3_12 : _leftBins3_c12.all (checkLeftBin (allLeftBlockRows[3]!).size (leftRowRawT 3) statePackT) = true := by decide +kernel
private theorem lbins_ok_3_13 : _leftBins3_c13.all (checkLeftBin (allLeftBlockRows[3]!).size (leftRowRawT 3) statePackT) = true := by decide +kernel
private theorem lbins_ok_3_14 : _leftBins3_c14.all (checkLeftBin (allLeftBlockRows[3]!).size (leftRowRawT 3) statePackT) = true := by decide +kernel
private theorem lbins_ok_3_15 : _leftBins3_c15.all (checkLeftBin (allLeftBlockRows[3]!).size (leftRowRawT 3) statePackT) = true := by decide +kernel
private theorem lbins_ok_3_16 : _leftBins3_c16.all (checkLeftBin (allLeftBlockRows[3]!).size (leftRowRawT 3) statePackT) = true := by decide +kernel
private theorem lbins_ok_3_17 : _leftBins3_c17.all (checkLeftBin (allLeftBlockRows[3]!).size (leftRowRawT 3) statePackT) = true := by decide +kernel
private theorem lbins_ok_3_18 : _leftBins3_c18.all (checkLeftBin (allLeftBlockRows[3]!).size (leftRowRawT 3) statePackT) = true := by decide +kernel

private theorem rbins_ok_3_0_a : (_rightBins3_c0.take 12).all (checkRightBin (allRightBlockRows[3]!).size (rightRowRawT 3) statePackT) = true := by decide +kernel
private theorem rbins_ok_3_0_b : (_rightBins3_c0.drop 12).all (checkRightBin (allRightBlockRows[3]!).size (rightRowRawT 3) statePackT) = true := by decide +kernel
private theorem rbins_ok_3_0 : _rightBins3_c0.all (checkRightBin (allRightBlockRows[3]!).size (rightRowRawT 3) statePackT) = true := by
  rw [← List.take_append_drop 12 _rightBins3_c0, List.all_append, rbins_ok_3_0_a, rbins_ok_3_0_b]; rfl
private theorem rbins_ok_3_1_a : (_rightBins3_c1.take 12).all (checkRightBin (allRightBlockRows[3]!).size (rightRowRawT 3) statePackT) = true := by decide +kernel
private theorem rbins_ok_3_1_b : (_rightBins3_c1.drop 12).all (checkRightBin (allRightBlockRows[3]!).size (rightRowRawT 3) statePackT) = true := by decide +kernel
private theorem rbins_ok_3_1 : _rightBins3_c1.all (checkRightBin (allRightBlockRows[3]!).size (rightRowRawT 3) statePackT) = true := by
  rw [← List.take_append_drop 12 _rightBins3_c1, List.all_append, rbins_ok_3_1_a, rbins_ok_3_1_b]; rfl
private theorem rbins_ok_3_2_a : (_rightBins3_c2.take 12).all (checkRightBin (allRightBlockRows[3]!).size (rightRowRawT 3) statePackT) = true := by decide +kernel
private theorem rbins_ok_3_2_b : (_rightBins3_c2.drop 12).all (checkRightBin (allRightBlockRows[3]!).size (rightRowRawT 3) statePackT) = true := by decide +kernel
private theorem rbins_ok_3_2 : _rightBins3_c2.all (checkRightBin (allRightBlockRows[3]!).size (rightRowRawT 3) statePackT) = true := by
  rw [← List.take_append_drop 12 _rightBins3_c2, List.all_append, rbins_ok_3_2_a, rbins_ok_3_2_b]; rfl
private theorem rbins_ok_3_3 : _rightBins3_c3.all (checkRightBin (allRightBlockRows[3]!).size (rightRowRawT 3) statePackT) = true := by decide +kernel
private theorem rbins_ok_3_4 : _rightBins3_c4.all (checkRightBin (allRightBlockRows[3]!).size (rightRowRawT 3) statePackT) = true := by decide +kernel
private theorem rbins_ok_3_5 : _rightBins3_c5.all (checkRightBin (allRightBlockRows[3]!).size (rightRowRawT 3) statePackT) = true := by decide +kernel
private theorem rbins_ok_3_6 : _rightBins3_c6.all (checkRightBin (allRightBlockRows[3]!).size (rightRowRawT 3) statePackT) = true := by decide +kernel
private theorem rbins_ok_3_7 : _rightBins3_c7.all (checkRightBin (allRightBlockRows[3]!).size (rightRowRawT 3) statePackT) = true := by decide +kernel
private theorem rbins_ok_3_8 : _rightBins3_c8.all (checkRightBin (allRightBlockRows[3]!).size (rightRowRawT 3) statePackT) = true := by decide +kernel
private theorem rbins_ok_3_9 : _rightBins3_c9.all (checkRightBin (allRightBlockRows[3]!).size (rightRowRawT 3) statePackT) = true := by decide +kernel
private theorem rbins_ok_3_10 : _rightBins3_c10.all (checkRightBin (allRightBlockRows[3]!).size (rightRowRawT 3) statePackT) = true := by decide +kernel
private theorem rbins_ok_3_11 : _rightBins3_c11.all (checkRightBin (allRightBlockRows[3]!).size (rightRowRawT 3) statePackT) = true := by decide +kernel
private theorem rbins_ok_3_12 : _rightBins3_c12.all (checkRightBin (allRightBlockRows[3]!).size (rightRowRawT 3) statePackT) = true := by decide +kernel
private theorem rbins_ok_3_13 : _rightBins3_c13.all (checkRightBin (allRightBlockRows[3]!).size (rightRowRawT 3) statePackT) = true := by decide +kernel

private theorem all_lbins_ok_3 : (allLeftBins[3]!).all (checkLeftBin (allLeftBlockRows[3]!).size (leftRowRawT 3) statePackT) = true := by
  have heq : allLeftBins[3]! = leftBins3 := rfl
  rw [heq]; unfold leftBins3
  simp only [List.all_append, lbins_ok_3_0, lbins_ok_3_1, lbins_ok_3_2, lbins_ok_3_3, lbins_ok_3_4, lbins_ok_3_5, lbins_ok_3_6, lbins_ok_3_7, lbins_ok_3_8, lbins_ok_3_9, lbins_ok_3_10, lbins_ok_3_11, lbins_ok_3_12, lbins_ok_3_13, lbins_ok_3_14, lbins_ok_3_15, lbins_ok_3_16, lbins_ok_3_17, lbins_ok_3_18, Bool.and_true]

private theorem all_rbins_ok_3 : (allRightBins[3]!).all (checkRightBin (allRightBlockRows[3]!).size (rightRowRawT 3) statePackT) = true := by
  have heq : allRightBins[3]! = rightBins3 := rfl
  rw [heq]; unfold rightBins3
  simp only [List.all_append, rbins_ok_3_0, rbins_ok_3_1, rbins_ok_3_2, rbins_ok_3_3, rbins_ok_3_4, rbins_ok_3_5, rbins_ok_3_6, rbins_ok_3_7, rbins_ok_3_8, rbins_ok_3_9, rbins_ok_3_10, rbins_ok_3_11, rbins_ok_3_12, rbins_ok_3_13, Bool.and_true]

theorem blockBins_ok_3 : checkBlockBins 3 = true := by
  unfold checkBlockBins; dsimp only
  rw [metaL_ok_3, all_lbins_ok_3, metaR_ok_3, all_rbins_ok_3]
  rfl

end C9aShannon.AggKernel
