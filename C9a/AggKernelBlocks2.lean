module

public import C9a.AggKernelCommon

@[expose] public section

namespace C9aShannon.AggKernel

open C9aShannon.AggData C9aShannon.BlocksData C9aShannon.AggIndexData

private theorem metaL_ok_2 : checkLeftBlockMeta 2 = true := by decide +kernel
private theorem metaR_ok_2 : checkRightBlockMeta 2 = true := by decide +kernel

private theorem lbins_ok_2_0_a : (_leftBins2_c0.take 12).all (checkLeftBin (allLeftBlockRows[2]!).size (leftRowRawT 2) statePackT) = true := by decide +kernel
private theorem lbins_ok_2_0_b : (_leftBins2_c0.drop 12).all (checkLeftBin (allLeftBlockRows[2]!).size (leftRowRawT 2) statePackT) = true := by decide +kernel
private theorem lbins_ok_2_0 : _leftBins2_c0.all (checkLeftBin (allLeftBlockRows[2]!).size (leftRowRawT 2) statePackT) = true := by
  rw [← List.take_append_drop 12 _leftBins2_c0, List.all_append, lbins_ok_2_0_a, lbins_ok_2_0_b]; rfl
private theorem lbins_ok_2_1_a : (_leftBins2_c1.take 12).all (checkLeftBin (allLeftBlockRows[2]!).size (leftRowRawT 2) statePackT) = true := by decide +kernel
private theorem lbins_ok_2_1_b : (_leftBins2_c1.drop 12).all (checkLeftBin (allLeftBlockRows[2]!).size (leftRowRawT 2) statePackT) = true := by decide +kernel
private theorem lbins_ok_2_1 : _leftBins2_c1.all (checkLeftBin (allLeftBlockRows[2]!).size (leftRowRawT 2) statePackT) = true := by
  rw [← List.take_append_drop 12 _leftBins2_c1, List.all_append, lbins_ok_2_1_a, lbins_ok_2_1_b]; rfl
private theorem lbins_ok_2_2_a : (_leftBins2_c2.take 12).all (checkLeftBin (allLeftBlockRows[2]!).size (leftRowRawT 2) statePackT) = true := by decide +kernel
private theorem lbins_ok_2_2_b : (_leftBins2_c2.drop 12).all (checkLeftBin (allLeftBlockRows[2]!).size (leftRowRawT 2) statePackT) = true := by decide +kernel
private theorem lbins_ok_2_2 : _leftBins2_c2.all (checkLeftBin (allLeftBlockRows[2]!).size (leftRowRawT 2) statePackT) = true := by
  rw [← List.take_append_drop 12 _leftBins2_c2, List.all_append, lbins_ok_2_2_a, lbins_ok_2_2_b]; rfl
private theorem lbins_ok_2_3 : _leftBins2_c3.all (checkLeftBin (allLeftBlockRows[2]!).size (leftRowRawT 2) statePackT) = true := by decide +kernel
private theorem lbins_ok_2_4 : _leftBins2_c4.all (checkLeftBin (allLeftBlockRows[2]!).size (leftRowRawT 2) statePackT) = true := by decide +kernel
private theorem lbins_ok_2_5 : _leftBins2_c5.all (checkLeftBin (allLeftBlockRows[2]!).size (leftRowRawT 2) statePackT) = true := by decide +kernel
private theorem lbins_ok_2_6 : _leftBins2_c6.all (checkLeftBin (allLeftBlockRows[2]!).size (leftRowRawT 2) statePackT) = true := by decide +kernel
private theorem lbins_ok_2_7 : _leftBins2_c7.all (checkLeftBin (allLeftBlockRows[2]!).size (leftRowRawT 2) statePackT) = true := by decide +kernel
private theorem lbins_ok_2_8 : _leftBins2_c8.all (checkLeftBin (allLeftBlockRows[2]!).size (leftRowRawT 2) statePackT) = true := by decide +kernel
private theorem lbins_ok_2_9 : _leftBins2_c9.all (checkLeftBin (allLeftBlockRows[2]!).size (leftRowRawT 2) statePackT) = true := by decide +kernel
private theorem lbins_ok_2_10 : _leftBins2_c10.all (checkLeftBin (allLeftBlockRows[2]!).size (leftRowRawT 2) statePackT) = true := by decide +kernel
private theorem lbins_ok_2_11 : _leftBins2_c11.all (checkLeftBin (allLeftBlockRows[2]!).size (leftRowRawT 2) statePackT) = true := by decide +kernel
private theorem lbins_ok_2_12 : _leftBins2_c12.all (checkLeftBin (allLeftBlockRows[2]!).size (leftRowRawT 2) statePackT) = true := by decide +kernel
private theorem lbins_ok_2_13 : _leftBins2_c13.all (checkLeftBin (allLeftBlockRows[2]!).size (leftRowRawT 2) statePackT) = true := by decide +kernel
private theorem lbins_ok_2_14 : _leftBins2_c14.all (checkLeftBin (allLeftBlockRows[2]!).size (leftRowRawT 2) statePackT) = true := by decide +kernel
private theorem lbins_ok_2_15 : _leftBins2_c15.all (checkLeftBin (allLeftBlockRows[2]!).size (leftRowRawT 2) statePackT) = true := by decide +kernel

private theorem rbins_ok_2_0_a : (_rightBins2_c0.take 12).all (checkRightBin (allRightBlockRows[2]!).size (rightRowRawT 2) statePackT) = true := by decide +kernel
private theorem rbins_ok_2_0_b : (_rightBins2_c0.drop 12).all (checkRightBin (allRightBlockRows[2]!).size (rightRowRawT 2) statePackT) = true := by decide +kernel
private theorem rbins_ok_2_0 : _rightBins2_c0.all (checkRightBin (allRightBlockRows[2]!).size (rightRowRawT 2) statePackT) = true := by
  rw [← List.take_append_drop 12 _rightBins2_c0, List.all_append, rbins_ok_2_0_a, rbins_ok_2_0_b]; rfl
private theorem rbins_ok_2_1_a : (_rightBins2_c1.take 12).all (checkRightBin (allRightBlockRows[2]!).size (rightRowRawT 2) statePackT) = true := by decide +kernel
private theorem rbins_ok_2_1_b : (_rightBins2_c1.drop 12).all (checkRightBin (allRightBlockRows[2]!).size (rightRowRawT 2) statePackT) = true := by decide +kernel
private theorem rbins_ok_2_1 : _rightBins2_c1.all (checkRightBin (allRightBlockRows[2]!).size (rightRowRawT 2) statePackT) = true := by
  rw [← List.take_append_drop 12 _rightBins2_c1, List.all_append, rbins_ok_2_1_a, rbins_ok_2_1_b]; rfl
private theorem rbins_ok_2_2_a : (_rightBins2_c2.take 12).all (checkRightBin (allRightBlockRows[2]!).size (rightRowRawT 2) statePackT) = true := by decide +kernel
private theorem rbins_ok_2_2_b : (_rightBins2_c2.drop 12).all (checkRightBin (allRightBlockRows[2]!).size (rightRowRawT 2) statePackT) = true := by decide +kernel
private theorem rbins_ok_2_2 : _rightBins2_c2.all (checkRightBin (allRightBlockRows[2]!).size (rightRowRawT 2) statePackT) = true := by
  rw [← List.take_append_drop 12 _rightBins2_c2, List.all_append, rbins_ok_2_2_a, rbins_ok_2_2_b]; rfl
private theorem rbins_ok_2_3 : _rightBins2_c3.all (checkRightBin (allRightBlockRows[2]!).size (rightRowRawT 2) statePackT) = true := by decide +kernel
private theorem rbins_ok_2_4 : _rightBins2_c4.all (checkRightBin (allRightBlockRows[2]!).size (rightRowRawT 2) statePackT) = true := by decide +kernel
private theorem rbins_ok_2_5 : _rightBins2_c5.all (checkRightBin (allRightBlockRows[2]!).size (rightRowRawT 2) statePackT) = true := by decide +kernel
private theorem rbins_ok_2_6 : _rightBins2_c6.all (checkRightBin (allRightBlockRows[2]!).size (rightRowRawT 2) statePackT) = true := by decide +kernel
private theorem rbins_ok_2_7 : _rightBins2_c7.all (checkRightBin (allRightBlockRows[2]!).size (rightRowRawT 2) statePackT) = true := by decide +kernel
private theorem rbins_ok_2_8 : _rightBins2_c8.all (checkRightBin (allRightBlockRows[2]!).size (rightRowRawT 2) statePackT) = true := by decide +kernel
private theorem rbins_ok_2_9 : _rightBins2_c9.all (checkRightBin (allRightBlockRows[2]!).size (rightRowRawT 2) statePackT) = true := by decide +kernel
private theorem rbins_ok_2_10 : _rightBins2_c10.all (checkRightBin (allRightBlockRows[2]!).size (rightRowRawT 2) statePackT) = true := by decide +kernel

private theorem all_lbins_ok_2 : (allLeftBins[2]!).all (checkLeftBin (allLeftBlockRows[2]!).size (leftRowRawT 2) statePackT) = true := by
  have heq : allLeftBins[2]! = leftBins2 := rfl
  rw [heq]; unfold leftBins2
  simp only [List.all_append, lbins_ok_2_0, lbins_ok_2_1, lbins_ok_2_2, lbins_ok_2_3, lbins_ok_2_4, lbins_ok_2_5, lbins_ok_2_6, lbins_ok_2_7, lbins_ok_2_8, lbins_ok_2_9, lbins_ok_2_10, lbins_ok_2_11, lbins_ok_2_12, lbins_ok_2_13, lbins_ok_2_14, lbins_ok_2_15, Bool.and_true]

private theorem all_rbins_ok_2 : (allRightBins[2]!).all (checkRightBin (allRightBlockRows[2]!).size (rightRowRawT 2) statePackT) = true := by
  have heq : allRightBins[2]! = rightBins2 := rfl
  rw [heq]; unfold rightBins2
  simp only [List.all_append, rbins_ok_2_0, rbins_ok_2_1, rbins_ok_2_2, rbins_ok_2_3, rbins_ok_2_4, rbins_ok_2_5, rbins_ok_2_6, rbins_ok_2_7, rbins_ok_2_8, rbins_ok_2_9, rbins_ok_2_10, Bool.and_true]

theorem blockBins_ok_2 : checkBlockBins 2 = true := by
  unfold checkBlockBins; dsimp only
  rw [metaL_ok_2, all_lbins_ok_2, metaR_ok_2, all_rbins_ok_2]
  rfl

end C9aShannon.AggKernel
