module

public import C9a.AggKernelCommon

@[expose] public section

namespace C9aShannon.AggKernel

open C9aShannon.AggData C9aShannon.BlocksData C9aShannon.AggIndexData

private theorem metaL_ok_0 : checkLeftBlockMeta 0 = true := by decide +kernel
private theorem metaR_ok_0 : checkRightBlockMeta 0 = true := by decide +kernel

private theorem lbins_ok_0_0_a : (_leftBins0_c0.take 12).all (checkLeftBin (allLeftBlockRows[0]!).size (leftRowRawT 0) statePackT) = true := by decide +kernel
private theorem lbins_ok_0_0_b : (_leftBins0_c0.drop 12).all (checkLeftBin (allLeftBlockRows[0]!).size (leftRowRawT 0) statePackT) = true := by decide +kernel
private theorem lbins_ok_0_0 : _leftBins0_c0.all (checkLeftBin (allLeftBlockRows[0]!).size (leftRowRawT 0) statePackT) = true := by
  rw [← List.take_append_drop 12 _leftBins0_c0, List.all_append, lbins_ok_0_0_a, lbins_ok_0_0_b]; rfl
private theorem lbins_ok_0_1_a : (_leftBins0_c1.take 12).all (checkLeftBin (allLeftBlockRows[0]!).size (leftRowRawT 0) statePackT) = true := by decide +kernel
private theorem lbins_ok_0_1_b : (_leftBins0_c1.drop 12).all (checkLeftBin (allLeftBlockRows[0]!).size (leftRowRawT 0) statePackT) = true := by decide +kernel
private theorem lbins_ok_0_1 : _leftBins0_c1.all (checkLeftBin (allLeftBlockRows[0]!).size (leftRowRawT 0) statePackT) = true := by
  rw [← List.take_append_drop 12 _leftBins0_c1, List.all_append, lbins_ok_0_1_a, lbins_ok_0_1_b]; rfl
private theorem lbins_ok_0_2_a : (_leftBins0_c2.take 12).all (checkLeftBin (allLeftBlockRows[0]!).size (leftRowRawT 0) statePackT) = true := by decide +kernel
private theorem lbins_ok_0_2_b : (_leftBins0_c2.drop 12).all (checkLeftBin (allLeftBlockRows[0]!).size (leftRowRawT 0) statePackT) = true := by decide +kernel
private theorem lbins_ok_0_2 : _leftBins0_c2.all (checkLeftBin (allLeftBlockRows[0]!).size (leftRowRawT 0) statePackT) = true := by
  rw [← List.take_append_drop 12 _leftBins0_c2, List.all_append, lbins_ok_0_2_a, lbins_ok_0_2_b]; rfl
private theorem lbins_ok_0_3 : _leftBins0_c3.all (checkLeftBin (allLeftBlockRows[0]!).size (leftRowRawT 0) statePackT) = true := by decide +kernel
private theorem lbins_ok_0_4 : _leftBins0_c4.all (checkLeftBin (allLeftBlockRows[0]!).size (leftRowRawT 0) statePackT) = true := by decide +kernel
private theorem lbins_ok_0_5 : _leftBins0_c5.all (checkLeftBin (allLeftBlockRows[0]!).size (leftRowRawT 0) statePackT) = true := by decide +kernel
private theorem lbins_ok_0_6 : _leftBins0_c6.all (checkLeftBin (allLeftBlockRows[0]!).size (leftRowRawT 0) statePackT) = true := by decide +kernel
private theorem lbins_ok_0_7 : _leftBins0_c7.all (checkLeftBin (allLeftBlockRows[0]!).size (leftRowRawT 0) statePackT) = true := by decide +kernel
private theorem lbins_ok_0_8 : _leftBins0_c8.all (checkLeftBin (allLeftBlockRows[0]!).size (leftRowRawT 0) statePackT) = true := by decide +kernel
private theorem lbins_ok_0_9 : _leftBins0_c9.all (checkLeftBin (allLeftBlockRows[0]!).size (leftRowRawT 0) statePackT) = true := by decide +kernel
private theorem lbins_ok_0_10 : _leftBins0_c10.all (checkLeftBin (allLeftBlockRows[0]!).size (leftRowRawT 0) statePackT) = true := by decide +kernel
private theorem lbins_ok_0_11 : _leftBins0_c11.all (checkLeftBin (allLeftBlockRows[0]!).size (leftRowRawT 0) statePackT) = true := by decide +kernel
private theorem lbins_ok_0_12 : _leftBins0_c12.all (checkLeftBin (allLeftBlockRows[0]!).size (leftRowRawT 0) statePackT) = true := by decide +kernel
private theorem lbins_ok_0_13 : _leftBins0_c13.all (checkLeftBin (allLeftBlockRows[0]!).size (leftRowRawT 0) statePackT) = true := by decide +kernel
private theorem lbins_ok_0_14 : _leftBins0_c14.all (checkLeftBin (allLeftBlockRows[0]!).size (leftRowRawT 0) statePackT) = true := by decide +kernel
private theorem lbins_ok_0_15 : _leftBins0_c15.all (checkLeftBin (allLeftBlockRows[0]!).size (leftRowRawT 0) statePackT) = true := by decide +kernel
private theorem lbins_ok_0_16 : _leftBins0_c16.all (checkLeftBin (allLeftBlockRows[0]!).size (leftRowRawT 0) statePackT) = true := by decide +kernel
private theorem lbins_ok_0_17 : _leftBins0_c17.all (checkLeftBin (allLeftBlockRows[0]!).size (leftRowRawT 0) statePackT) = true := by decide +kernel
private theorem lbins_ok_0_18 : _leftBins0_c18.all (checkLeftBin (allLeftBlockRows[0]!).size (leftRowRawT 0) statePackT) = true := by decide +kernel
private theorem lbins_ok_0_19 : _leftBins0_c19.all (checkLeftBin (allLeftBlockRows[0]!).size (leftRowRawT 0) statePackT) = true := by decide +kernel
private theorem lbins_ok_0_20 : _leftBins0_c20.all (checkLeftBin (allLeftBlockRows[0]!).size (leftRowRawT 0) statePackT) = true := by decide +kernel
private theorem lbins_ok_0_21 : _leftBins0_c21.all (checkLeftBin (allLeftBlockRows[0]!).size (leftRowRawT 0) statePackT) = true := by decide +kernel

private theorem rbins_ok_0_0_a : (_rightBins0_c0.take 12).all (checkRightBin (allRightBlockRows[0]!).size (rightRowRawT 0) statePackT) = true := by decide +kernel
private theorem rbins_ok_0_0_b : (_rightBins0_c0.drop 12).all (checkRightBin (allRightBlockRows[0]!).size (rightRowRawT 0) statePackT) = true := by decide +kernel
private theorem rbins_ok_0_0 : _rightBins0_c0.all (checkRightBin (allRightBlockRows[0]!).size (rightRowRawT 0) statePackT) = true := by
  rw [← List.take_append_drop 12 _rightBins0_c0, List.all_append, rbins_ok_0_0_a, rbins_ok_0_0_b]; rfl
private theorem rbins_ok_0_1_a : (_rightBins0_c1.take 12).all (checkRightBin (allRightBlockRows[0]!).size (rightRowRawT 0) statePackT) = true := by decide +kernel
private theorem rbins_ok_0_1_b : (_rightBins0_c1.drop 12).all (checkRightBin (allRightBlockRows[0]!).size (rightRowRawT 0) statePackT) = true := by decide +kernel
private theorem rbins_ok_0_1 : _rightBins0_c1.all (checkRightBin (allRightBlockRows[0]!).size (rightRowRawT 0) statePackT) = true := by
  rw [← List.take_append_drop 12 _rightBins0_c1, List.all_append, rbins_ok_0_1_a, rbins_ok_0_1_b]; rfl
private theorem rbins_ok_0_2_a : (_rightBins0_c2.take 12).all (checkRightBin (allRightBlockRows[0]!).size (rightRowRawT 0) statePackT) = true := by decide +kernel
private theorem rbins_ok_0_2_b : (_rightBins0_c2.drop 12).all (checkRightBin (allRightBlockRows[0]!).size (rightRowRawT 0) statePackT) = true := by decide +kernel
private theorem rbins_ok_0_2 : _rightBins0_c2.all (checkRightBin (allRightBlockRows[0]!).size (rightRowRawT 0) statePackT) = true := by
  rw [← List.take_append_drop 12 _rightBins0_c2, List.all_append, rbins_ok_0_2_a, rbins_ok_0_2_b]; rfl
private theorem rbins_ok_0_3 : _rightBins0_c3.all (checkRightBin (allRightBlockRows[0]!).size (rightRowRawT 0) statePackT) = true := by decide +kernel
private theorem rbins_ok_0_4 : _rightBins0_c4.all (checkRightBin (allRightBlockRows[0]!).size (rightRowRawT 0) statePackT) = true := by decide +kernel
private theorem rbins_ok_0_5 : _rightBins0_c5.all (checkRightBin (allRightBlockRows[0]!).size (rightRowRawT 0) statePackT) = true := by decide +kernel
private theorem rbins_ok_0_6 : _rightBins0_c6.all (checkRightBin (allRightBlockRows[0]!).size (rightRowRawT 0) statePackT) = true := by decide +kernel
private theorem rbins_ok_0_7 : _rightBins0_c7.all (checkRightBin (allRightBlockRows[0]!).size (rightRowRawT 0) statePackT) = true := by decide +kernel
private theorem rbins_ok_0_8 : _rightBins0_c8.all (checkRightBin (allRightBlockRows[0]!).size (rightRowRawT 0) statePackT) = true := by decide +kernel
private theorem rbins_ok_0_9 : _rightBins0_c9.all (checkRightBin (allRightBlockRows[0]!).size (rightRowRawT 0) statePackT) = true := by decide +kernel
private theorem rbins_ok_0_10 : _rightBins0_c10.all (checkRightBin (allRightBlockRows[0]!).size (rightRowRawT 0) statePackT) = true := by decide +kernel
private theorem rbins_ok_0_11 : _rightBins0_c11.all (checkRightBin (allRightBlockRows[0]!).size (rightRowRawT 0) statePackT) = true := by decide +kernel
private theorem rbins_ok_0_12 : _rightBins0_c12.all (checkRightBin (allRightBlockRows[0]!).size (rightRowRawT 0) statePackT) = true := by decide +kernel
private theorem rbins_ok_0_13 : _rightBins0_c13.all (checkRightBin (allRightBlockRows[0]!).size (rightRowRawT 0) statePackT) = true := by decide +kernel
private theorem rbins_ok_0_14 : _rightBins0_c14.all (checkRightBin (allRightBlockRows[0]!).size (rightRowRawT 0) statePackT) = true := by decide +kernel
private theorem rbins_ok_0_15 : _rightBins0_c15.all (checkRightBin (allRightBlockRows[0]!).size (rightRowRawT 0) statePackT) = true := by decide +kernel
private theorem rbins_ok_0_16 : _rightBins0_c16.all (checkRightBin (allRightBlockRows[0]!).size (rightRowRawT 0) statePackT) = true := by decide +kernel
private theorem rbins_ok_0_17 : _rightBins0_c17.all (checkRightBin (allRightBlockRows[0]!).size (rightRowRawT 0) statePackT) = true := by decide +kernel

private theorem all_lbins_ok_0 : (allLeftBins[0]!).all (checkLeftBin (allLeftBlockRows[0]!).size (leftRowRawT 0) statePackT) = true := by
  have heq : allLeftBins[0]! = leftBins0 := rfl
  rw [heq]; unfold leftBins0
  simp only [List.all_append, lbins_ok_0_0, lbins_ok_0_1, lbins_ok_0_2, lbins_ok_0_3, lbins_ok_0_4, lbins_ok_0_5, lbins_ok_0_6, lbins_ok_0_7, lbins_ok_0_8, lbins_ok_0_9, lbins_ok_0_10, lbins_ok_0_11, lbins_ok_0_12, lbins_ok_0_13, lbins_ok_0_14, lbins_ok_0_15, lbins_ok_0_16, lbins_ok_0_17, lbins_ok_0_18, lbins_ok_0_19, lbins_ok_0_20, lbins_ok_0_21, Bool.and_true]

private theorem all_rbins_ok_0 : (allRightBins[0]!).all (checkRightBin (allRightBlockRows[0]!).size (rightRowRawT 0) statePackT) = true := by
  have heq : allRightBins[0]! = rightBins0 := rfl
  rw [heq]; unfold rightBins0
  simp only [List.all_append, rbins_ok_0_0, rbins_ok_0_1, rbins_ok_0_2, rbins_ok_0_3, rbins_ok_0_4, rbins_ok_0_5, rbins_ok_0_6, rbins_ok_0_7, rbins_ok_0_8, rbins_ok_0_9, rbins_ok_0_10, rbins_ok_0_11, rbins_ok_0_12, rbins_ok_0_13, rbins_ok_0_14, rbins_ok_0_15, rbins_ok_0_16, rbins_ok_0_17, Bool.and_true]

theorem blockBins_ok_0 : checkBlockBins 0 = true := by
  unfold checkBlockBins; dsimp only
  rw [metaL_ok_0, all_lbins_ok_0, metaR_ok_0, all_rbins_ok_0]
  rfl

end C9aShannon.AggKernel
