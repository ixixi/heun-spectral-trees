module
public import HeunSpectralTrees.Phase.LowChunk0
public import HeunSpectralTrees.Phase.LowChunk1
public import HeunSpectralTrees.Phase.LowChunk2
public import HeunSpectralTrees.Phase.LowChunk3
public import HeunSpectralTrees.Phase.LowChunk4
public import HeunSpectralTrees.Phase.LowChunk5
public import HeunSpectralTrees.Phase.LowChunk6
public import HeunSpectralTrees.Phase.LowChunk7
public import HeunSpectralTrees.Phase.LowChunk8
public import HeunSpectralTrees.Phase.LowChunk9
public import HeunSpectralTrees.Phase.HalfChunk0
public import HeunSpectralTrees.Phase.HalfChunk1
public import HeunSpectralTrees.Phase.HalfChunk2
public import HeunSpectralTrees.Phase.HalfChunk3
public import HeunSpectralTrees.Phase.HighChunk0
public import HeunSpectralTrees.Phase.HighChunk1
public import HeunSpectralTrees.Phase.HighChunk2
public import HeunSpectralTrees.Phase.TopChunk0
public import HeunSpectralTrees.Phase.TopChunk1

public section
namespace HeunSpectralTrees.Phase.Grid

theorem lowPanel : panel .low = true := by
  have combine : ([3, 0] ++ [1, 2, 200] ++ [6, 9, 12, 15] ++ [18, 21, 24, 27, 30] ++ [33, 36, 39, 42, 45] ++ [48, 51, 54, 57, 60, 63] ++ [66, 69, 72, 75, 78, 81, 84] ++ [87, 90, 93, 96, 99, 102, 105, 108] ++ [111, 114, 117, 120, 123, 126, 129, 132, 135, 138, 141, 144] ++ [147, 150, 153, 156, 159, 162, 165, 168, 171, 174, 177, 180, 183, 186, 189, 192, 195, 198]).all (row .low) = true := by
    simp only [List.all_append,lowChunk0,lowChunk1,lowChunk2,lowChunk3,lowChunk4,lowChunk5,lowChunk6,lowChunk7,lowChunk8,lowChunk9, Bool.and_true]
  rw [panel,List.all_eq_true]
  intro i hi
  apply List.all_eq_true.mp combine
  have hs : (rows .low).all (fun j => ([3, 0] ++ [1, 2, 200] ++ [6, 9, 12, 15] ++ [18, 21, 24, 27, 30] ++ [33, 36, 39, 42, 45] ++ [48, 51, 54, 57, 60, 63] ++ [66, 69, 72, 75, 78, 81, 84] ++ [87, 90, 93, 96, 99, 102, 105, 108] ++ [111, 114, 117, 120, 123, 126, 129, 132, 135, 138, 141, 144] ++ [147, 150, 153, 156, 159, 162, 165, 168, 171, 174, 177, 180, 183, 186, 189, 192, 195, 198]).contains j) = true := by
    decide +kernel
  exact List.contains_iff_mem.mp (List.all_eq_true.mp hs i hi)

theorem halfPanel : panel .half = true := by
  have combine : ([3, 0, 1, 2, 150, 6, 9] ++ [12, 15, 18, 21, 24, 27, 30, 33, 36, 39] ++ [42, 45, 48, 51, 54, 57, 60, 63, 66, 69, 72, 75, 78, 81] ++ [84, 87, 90, 93, 96, 99, 102, 105, 108, 111, 114, 117, 120, 123, 126, 129, 132, 135, 138, 141, 144, 147]).all (row .half) = true := by
    simp only [List.all_append,halfChunk0,halfChunk1,halfChunk2,halfChunk3, Bool.and_true]
  rw [panel,List.all_eq_true]
  intro i hi
  apply List.all_eq_true.mp combine
  have hs : (rows .half).all (fun j => ([3, 0, 1, 2, 150, 6, 9] ++ [12, 15, 18, 21, 24, 27, 30, 33, 36, 39] ++ [42, 45, 48, 51, 54, 57, 60, 63, 66, 69, 72, 75, 78, 81] ++ [84, 87, 90, 93, 96, 99, 102, 105, 108, 111, 114, 117, 120, 123, 126, 129, 132, 135, 138, 141, 144, 147]).contains j) = true := by
    decide +kernel
  exact List.contains_iff_mem.mp (List.all_eq_true.mp hs i hi)

theorem highPanel : panel .high = true := by
  have combine : ([3, 0, 1, 2, 200, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 39, 42, 45, 48, 51, 54, 57, 60, 63, 66, 69, 72, 75, 78, 81, 84, 87, 90, 93, 96, 99, 102, 105, 108, 111] ++ [114, 117, 120, 123, 126, 129, 132, 135, 138, 141, 144, 147, 150, 153, 156, 159, 162, 165] ++ [168, 171, 174, 177, 180, 183, 186, 189, 192, 195, 198]).all (row .high) = true := by
    simp only [List.all_append,highChunk0,highChunk1,highChunk2, Bool.and_true]
  rw [panel,List.all_eq_true]
  intro i hi
  apply List.all_eq_true.mp combine
  have hs : (rows .high).all (fun j => ([3, 0, 1, 2, 200, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 39, 42, 45, 48, 51, 54, 57, 60, 63, 66, 69, 72, 75, 78, 81, 84, 87, 90, 93, 96, 99, 102, 105, 108, 111] ++ [114, 117, 120, 123, 126, 129, 132, 135, 138, 141, 144, 147, 150, 153, 156, 159, 162, 165] ++ [168, 171, 174, 177, 180, 183, 186, 189, 192, 195, 198]).contains j) = true := by
    decide +kernel
  exact List.contains_iff_mem.mp (List.all_eq_true.mp hs i hi)

theorem topPanel : panel .top = true := by
  have combine : ([300, 200, 203, 206, 209, 212, 215, 218, 221, 224, 227, 230, 233, 236, 239, 242, 245] ++ [248, 251, 254, 257, 260, 263, 266, 269, 272, 275, 278, 281, 284, 287, 290, 293, 296, 299]).all (row .top) = true := by
    simp only [List.all_append,topChunk0,topChunk1, Bool.and_true]
  rw [panel,List.all_eq_true]
  intro i hi
  apply List.all_eq_true.mp combine
  have hs : (rows .top).all (fun j => ([300, 200, 203, 206, 209, 212, 215, 218, 221, 224, 227, 230, 233, 236, 239, 242, 245] ++ [248, 251, 254, 257, 260, 263, 266, 269, 272, 275, 278, 281, 284, 287, 290, 293, 296, 299]).contains j) = true := by
    decide +kernel
  exact List.contains_iff_mem.mp (List.all_eq_true.mp hs i hi)

theorem all_panels (p : Panel) : panel p = true := by
  cases p
  · exact halfPanel
  · exact lowPanel
  · exact highPanel
  · exact topPanel

end HeunSpectralTrees.Phase.Grid
