module

public import C9a.AggKernelCommon

@[expose] public section

namespace C9aShannon.AggKernel

open C9aShannon.AggData C9aShannon.BlocksData C9aShannon.AggIndexData

private theorem metaL_ok_1 : checkLeftBlockMeta 1 = true := by decide +kernel
private theorem metaR_ok_1 : checkRightBlockMeta 1 = true := by decide +kernel

private theorem lbins_ok_1_0_a : (_leftBins1_c0.take 12).all (checkLeftBin (allLeftBlockRows[1]!).size (leftRowRawT 1) statePackT) = true := by decide +kernel
private theorem lbins_ok_1_0_b : (_leftBins1_c0.drop 12).all (checkLeftBin (allLeftBlockRows[1]!).size (leftRowRawT 1) statePackT) = true := by decide +kernel
private theorem lbins_ok_1_0 : _leftBins1_c0.all (checkLeftBin (allLeftBlockRows[1]!).size (leftRowRawT 1) statePackT) = true := by
  rw [← List.take_append_drop 12 _leftBins1_c0, List.all_append, lbins_ok_1_0_a, lbins_ok_1_0_b]; rfl
private theorem lbins_ok_1_1_a : (_leftBins1_c1.take 12).all (checkLeftBin (allLeftBlockRows[1]!).size (leftRowRawT 1) statePackT) = true := by decide +kernel
private theorem lbins_ok_1_1_b : (_leftBins1_c1.drop 12).all (checkLeftBin (allLeftBlockRows[1]!).size (leftRowRawT 1) statePackT) = true := by decide +kernel
private theorem lbins_ok_1_1 : _leftBins1_c1.all (checkLeftBin (allLeftBlockRows[1]!).size (leftRowRawT 1) statePackT) = true := by
  rw [← List.take_append_drop 12 _leftBins1_c1, List.all_append, lbins_ok_1_1_a, lbins_ok_1_1_b]; rfl
private theorem lbins_ok_1_2_a : (_leftBins1_c2.take 12).all (checkLeftBin (allLeftBlockRows[1]!).size (leftRowRawT 1) statePackT) = true := by decide +kernel
private theorem lbins_ok_1_2_b : (_leftBins1_c2.drop 12).all (checkLeftBin (allLeftBlockRows[1]!).size (leftRowRawT 1) statePackT) = true := by decide +kernel
private theorem lbins_ok_1_2 : _leftBins1_c2.all (checkLeftBin (allLeftBlockRows[1]!).size (leftRowRawT 1) statePackT) = true := by
  rw [← List.take_append_drop 12 _leftBins1_c2, List.all_append, lbins_ok_1_2_a, lbins_ok_1_2_b]; rfl
private theorem lbins_ok_1_3 : _leftBins1_c3.all (checkLeftBin (allLeftBlockRows[1]!).size (leftRowRawT 1) statePackT) = true := by decide +kernel
private theorem lbins_ok_1_4 : _leftBins1_c4.all (checkLeftBin (allLeftBlockRows[1]!).size (leftRowRawT 1) statePackT) = true := by decide +kernel
private theorem lbins_ok_1_5 : _leftBins1_c5.all (checkLeftBin (allLeftBlockRows[1]!).size (leftRowRawT 1) statePackT) = true := by decide +kernel
private theorem lbins_ok_1_6 : _leftBins1_c6.all (checkLeftBin (allLeftBlockRows[1]!).size (leftRowRawT 1) statePackT) = true := by decide +kernel
private theorem lbins_ok_1_7 : _leftBins1_c7.all (checkLeftBin (allLeftBlockRows[1]!).size (leftRowRawT 1) statePackT) = true := by decide +kernel
private theorem lbins_ok_1_8 : _leftBins1_c8.all (checkLeftBin (allLeftBlockRows[1]!).size (leftRowRawT 1) statePackT) = true := by decide +kernel
private theorem lbins_ok_1_9 : _leftBins1_c9.all (checkLeftBin (allLeftBlockRows[1]!).size (leftRowRawT 1) statePackT) = true := by decide +kernel
private theorem lbins_ok_1_10 : _leftBins1_c10.all (checkLeftBin (allLeftBlockRows[1]!).size (leftRowRawT 1) statePackT) = true := by decide +kernel
private theorem lbins_ok_1_11 : _leftBins1_c11.all (checkLeftBin (allLeftBlockRows[1]!).size (leftRowRawT 1) statePackT) = true := by decide +kernel
private theorem lbins_ok_1_12 : _leftBins1_c12.all (checkLeftBin (allLeftBlockRows[1]!).size (leftRowRawT 1) statePackT) = true := by decide +kernel
private theorem lbins_ok_1_13 : _leftBins1_c13.all (checkLeftBin (allLeftBlockRows[1]!).size (leftRowRawT 1) statePackT) = true := by decide +kernel
private theorem lbins_ok_1_14 : _leftBins1_c14.all (checkLeftBin (allLeftBlockRows[1]!).size (leftRowRawT 1) statePackT) = true := by decide +kernel
private theorem lbins_ok_1_15 : _leftBins1_c15.all (checkLeftBin (allLeftBlockRows[1]!).size (leftRowRawT 1) statePackT) = true := by decide +kernel
private theorem lbins_ok_1_16 : _leftBins1_c16.all (checkLeftBin (allLeftBlockRows[1]!).size (leftRowRawT 1) statePackT) = true := by decide +kernel
private theorem lbins_ok_1_17 : _leftBins1_c17.all (checkLeftBin (allLeftBlockRows[1]!).size (leftRowRawT 1) statePackT) = true := by decide +kernel
private theorem lbins_ok_1_18 : _leftBins1_c18.all (checkLeftBin (allLeftBlockRows[1]!).size (leftRowRawT 1) statePackT) = true := by decide +kernel

private theorem rbins_ok_1_0_a : (_rightBins1_c0.take 12).all (checkRightBin (allRightBlockRows[1]!).size (rightRowRawT 1) statePackT) = true := by decide +kernel
private theorem rbins_ok_1_0_b : (_rightBins1_c0.drop 12).all (checkRightBin (allRightBlockRows[1]!).size (rightRowRawT 1) statePackT) = true := by decide +kernel
private theorem rbins_ok_1_0 : _rightBins1_c0.all (checkRightBin (allRightBlockRows[1]!).size (rightRowRawT 1) statePackT) = true := by
  rw [← List.take_append_drop 12 _rightBins1_c0, List.all_append, rbins_ok_1_0_a, rbins_ok_1_0_b]; rfl
private theorem rbins_ok_1_1_a : (_rightBins1_c1.take 12).all (checkRightBin (allRightBlockRows[1]!).size (rightRowRawT 1) statePackT) = true := by decide +kernel
private theorem rbins_ok_1_1_b : (_rightBins1_c1.drop 12).all (checkRightBin (allRightBlockRows[1]!).size (rightRowRawT 1) statePackT) = true := by decide +kernel
private theorem rbins_ok_1_1 : _rightBins1_c1.all (checkRightBin (allRightBlockRows[1]!).size (rightRowRawT 1) statePackT) = true := by
  rw [← List.take_append_drop 12 _rightBins1_c1, List.all_append, rbins_ok_1_1_a, rbins_ok_1_1_b]; rfl
private theorem rbins_ok_1_2_a : (_rightBins1_c2.take 12).all (checkRightBin (allRightBlockRows[1]!).size (rightRowRawT 1) statePackT) = true := by decide +kernel
private theorem rbins_ok_1_2_b : (_rightBins1_c2.drop 12).all (checkRightBin (allRightBlockRows[1]!).size (rightRowRawT 1) statePackT) = true := by decide +kernel
private theorem rbins_ok_1_2 : _rightBins1_c2.all (checkRightBin (allRightBlockRows[1]!).size (rightRowRawT 1) statePackT) = true := by
  rw [← List.take_append_drop 12 _rightBins1_c2, List.all_append, rbins_ok_1_2_a, rbins_ok_1_2_b]; rfl
private theorem rbins_ok_1_3 : _rightBins1_c3.all (checkRightBin (allRightBlockRows[1]!).size (rightRowRawT 1) statePackT) = true := by decide +kernel
private theorem rbins_ok_1_4 : _rightBins1_c4.all (checkRightBin (allRightBlockRows[1]!).size (rightRowRawT 1) statePackT) = true := by decide +kernel
private theorem rbins_ok_1_5 : _rightBins1_c5.all (checkRightBin (allRightBlockRows[1]!).size (rightRowRawT 1) statePackT) = true := by decide +kernel
private theorem rbins_ok_1_6 : _rightBins1_c6.all (checkRightBin (allRightBlockRows[1]!).size (rightRowRawT 1) statePackT) = true := by decide +kernel
private theorem rbins_ok_1_7 : _rightBins1_c7.all (checkRightBin (allRightBlockRows[1]!).size (rightRowRawT 1) statePackT) = true := by decide +kernel
private theorem rbins_ok_1_8 : _rightBins1_c8.all (checkRightBin (allRightBlockRows[1]!).size (rightRowRawT 1) statePackT) = true := by decide +kernel
private theorem rbins_ok_1_9 : _rightBins1_c9.all (checkRightBin (allRightBlockRows[1]!).size (rightRowRawT 1) statePackT) = true := by decide +kernel
private theorem rbins_ok_1_10 : _rightBins1_c10.all (checkRightBin (allRightBlockRows[1]!).size (rightRowRawT 1) statePackT) = true := by decide +kernel
private theorem rbins_ok_1_11 : _rightBins1_c11.all (checkRightBin (allRightBlockRows[1]!).size (rightRowRawT 1) statePackT) = true := by decide +kernel
private theorem rbins_ok_1_12 : _rightBins1_c12.all (checkRightBin (allRightBlockRows[1]!).size (rightRowRawT 1) statePackT) = true := by decide +kernel
private theorem rbins_ok_1_13 : _rightBins1_c13.all (checkRightBin (allRightBlockRows[1]!).size (rightRowRawT 1) statePackT) = true := by decide +kernel

private theorem all_lbins_ok_1 : (allLeftBins[1]!).all (checkLeftBin (allLeftBlockRows[1]!).size (leftRowRawT 1) statePackT) = true := by
  have heq : allLeftBins[1]! = leftBins1 := rfl
  rw [heq]; unfold leftBins1
  simp only [List.all_append, lbins_ok_1_0, lbins_ok_1_1, lbins_ok_1_2, lbins_ok_1_3, lbins_ok_1_4, lbins_ok_1_5, lbins_ok_1_6, lbins_ok_1_7, lbins_ok_1_8, lbins_ok_1_9, lbins_ok_1_10, lbins_ok_1_11, lbins_ok_1_12, lbins_ok_1_13, lbins_ok_1_14, lbins_ok_1_15, lbins_ok_1_16, lbins_ok_1_17, lbins_ok_1_18, Bool.and_true]

private theorem all_rbins_ok_1 : (allRightBins[1]!).all (checkRightBin (allRightBlockRows[1]!).size (rightRowRawT 1) statePackT) = true := by
  have heq : allRightBins[1]! = rightBins1 := rfl
  rw [heq]; unfold rightBins1
  simp only [List.all_append, rbins_ok_1_0, rbins_ok_1_1, rbins_ok_1_2, rbins_ok_1_3, rbins_ok_1_4, rbins_ok_1_5, rbins_ok_1_6, rbins_ok_1_7, rbins_ok_1_8, rbins_ok_1_9, rbins_ok_1_10, rbins_ok_1_11, rbins_ok_1_12, rbins_ok_1_13, Bool.and_true]

theorem blockBins_ok_1 : checkBlockBins 1 = true := by
  unfold checkBlockBins; dsimp only
  rw [metaL_ok_1, all_lbins_ok_1, metaR_ok_1, all_rbins_ok_1]
  rfl

end C9aShannon.AggKernel
