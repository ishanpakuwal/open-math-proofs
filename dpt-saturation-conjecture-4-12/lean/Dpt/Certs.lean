import Dpt.Check
namespace Dpt
theorem starts4_eq : starts 4 = [(11,13,14)] := by decide +kernel
theorem ok4_0 : checkStart 4 (11,13,14) [(11,0),(3,0)] = some [] := by decide +kernel
theorem starts5_eq : starts 5 = [(11,13,30), (11,29,14), (11,29,30), (27,13,14), (27,13,30), (27,29,14), (27,29,30)] := by decide +kernel
theorem ok5_0 : checkStart 5 (11,13,30) [(30,0),(11,0)] = some [] := by decide +kernel
theorem ok5_1 : checkStart 5 (11,29,14) [(29,1),(11,1)] = some [] := by decide +kernel
theorem ok5_2 : checkStart 5 (11,29,30) [(29,1),(11,0)] = some [] := by decide +kernel
theorem ok5_3 : checkStart 5 (27,13,14) [(27,2),(13,2)] = some [] := by decide +kernel
theorem ok5_4 : checkStart 5 (27,13,30) [(27,2),(13,0)] = some [] := by decide +kernel
theorem ok5_5 : checkStart 5 (27,29,14) [(27,2),(14,1)] = some [] := by decide +kernel
theorem ok5_6 : checkStart 5 (27,29,30) [(27,2),(29,0),(13,0),(29,0),(9,0)] = some [] := by decide +kernel
theorem starts6_eq : starts 6 = [(11,13,62), (11,29,46), (11,29,62), (11,45,30), (11,45,62), (11,61,14), (11,61,30), (11,61,46), (11,61,62), (27,13,46), (27,13,62), (27,29,46), (27,29,62), (27,45,14), (27,45,30), (27,45,46), (27,45,62), (27,61,14), (27,61,30), (27,61,46), (27,61,62), (43,13,30), (43,13,62), (43,29,14), (43,29,30), (43,29,46), (43,29,62), (43,45,30), (43,45,62), (43,61,14), (43,61,30), (43,61,46), (43,61,62), (59,13,14), (59,13,30), (59,13,46), (59,13,62), (59,29,14), (59,29,30), (59,29,46), (59,29,62), (59,45,14), (59,45,30), (59,45,46), (59,45,62), (59,61,14), (59,61,30), (59,61,46), (59,61,62)] := by decide +kernel
theorem ok6_0 : checkStart 6 (11,13,62) [(62,0),(11,0)] = some [] := by decide +kernel
theorem ok6_1 : checkStart 6 (11,29,46) [(11,0),(46,0),(29,0),(3,0),(3,0),(3,0),(3,0),(9,0)] = some [] := by decide +kernel
theorem ok6_2 : checkStart 6 (11,29,62) [(62,0),(11,0)] = some [] := by decide +kernel
theorem ok6_3 : checkStart 6 (11,45,30) [(11,0),(30,0),(45,0),(3,0),(3,0),(3,0),(3,0),(9,0)] = some [] := by decide +kernel
theorem ok6_4 : checkStart 6 (11,45,62) [(62,0),(11,0)] = some [] := by decide +kernel
theorem ok6_5 : checkStart 6 (11,61,14) [(61,1),(11,1)] = some [] := by decide +kernel
theorem ok6_6 : checkStart 6 (11,61,30) [(61,1),(11,1)] = some [] := by decide +kernel
theorem ok6_7 : checkStart 6 (11,61,46) [(61,1),(11,1)] = some [] := by decide +kernel
theorem ok6_8 : checkStart 6 (11,61,62) [(61,1),(11,0)] = some [] := by decide +kernel
theorem ok6_9 : checkStart 6 (27,13,46) [(13,0),(46,0),(27,0),(5,0),(5,0),(5,0),(5,0),(9,0)] = some [] := by decide +kernel
theorem ok6_10 : checkStart 6 (27,13,62) [(62,0),(13,0)] = some [] := by decide +kernel
theorem ok6_11 : checkStart 6 (27,29,46) [(27,2),(46,1),(5,2),(5,2),(5,0),(5,0),(6,1),(6,1),(6,1),(6,1),(6,1),(6,1),(12,2),(12,2),(20,2)] = some [] := by decide +kernel
theorem ok6_12 : checkStart 6 (27,29,62) [(62,0),(27,0),(11,0),(11,0),(11,0),(25,0),(27,0),(19,0),(19,0),(19,0),(25,0)] = some [] := by decide +kernel
theorem ok6_13 : checkStart 6 (27,45,14) [(14,1),(45,1),(27,1),(6,1),(6,1),(6,1),(6,1),(10,1)] = some [] := by decide +kernel
theorem ok6_14 : checkStart 6 (27,45,30) [(27,2),(45,0),(5,0),(5,0),(5,0),(5,0),(5,0),(5,0),(5,0),(6,2),(6,1),(6,1),(12,2),(12,2),(20,2)] = some [] := by decide +kernel
theorem ok6_15 : checkStart 6 (27,45,46) [(45,1),(27,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(6,1),(6,1),(6,1),(10,1),(10,1),(34,1)] = some [] := by decide +kernel
theorem ok6_16 : checkStart 6 (27,45,62) [(62,0),(27,0),(11,0),(11,0),(11,0),(25,0),(25,0)] = some [] := by decide +kernel
theorem ok6_17 : checkStart 6 (27,61,14) [(61,1),(14,1)] = some [] := by decide +kernel
theorem ok6_18 : checkStart 6 (27,61,30) [(61,1),(27,0),(27,1),(26,0),(11,0),(11,0),(17,0),(27,0),(27,1),(26,0),(9,0),(9,0),(19,0)] = some [] := by decide +kernel
theorem ok6_19 : checkStart 6 (27,61,46) [(61,1),(27,0),(11,1),(11,1),(11,1),(17,0),(17,0)] = some [] := by decide +kernel
theorem ok6_20 : checkStart 6 (27,61,62) [(61,1),(62,0),(27,0),(27,0),(62,0),(27,0),(27,0)] = some [] := by decide +kernel
theorem ok6_21 : checkStart 6 (43,13,30) [(13,0),(30,0),(43,0),(5,0),(5,0),(5,0),(5,0),(9,0)] = some [] := by decide +kernel
theorem ok6_22 : checkStart 6 (43,13,62) [(62,0),(13,0)] = some [] := by decide +kernel
theorem ok6_23 : checkStart 6 (43,29,14) [(14,1),(29,1),(43,1),(6,1),(6,1),(6,1),(6,1),(10,1)] = some [] := by decide +kernel
theorem ok6_24 : checkStart 6 (43,29,30) [(29,1),(43,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(6,1),(6,1),(6,1),(10,1),(10,1),(18,1)] = some [] := by decide +kernel
theorem ok6_25 : checkStart 6 (43,29,46) [(43,2),(29,0),(5,0),(5,0),(5,0),(5,0),(5,0),(5,0),(5,0),(6,2),(6,1),(6,1),(12,2),(12,2),(36,2)] = some [] := by decide +kernel
theorem ok6_26 : checkStart 6 (43,29,62) [(62,0),(29,0),(13,0),(13,0),(13,0),(25,0),(25,0)] = some [] := by decide +kernel
theorem ok6_27 : checkStart 6 (43,45,30) [(43,2),(30,1),(5,2),(5,2),(5,0),(5,0),(6,1),(6,1),(6,1),(6,1),(6,1),(6,1),(12,2),(12,2),(36,2)] = some [] := by decide +kernel
theorem ok6_28 : checkStart 6 (43,45,62) [(62,0),(43,0),(11,0),(11,0),(11,0),(41,0),(43,0),(35,0),(35,0),(35,0),(41,0)] = some [] := by decide +kernel
theorem ok6_29 : checkStart 6 (43,61,14) [(61,1),(14,1)] = some [] := by decide +kernel
theorem ok6_30 : checkStart 6 (43,61,30) [(61,1),(30,1),(14,1),(14,1),(14,1),(26,1),(26,1)] = some [] := by decide +kernel
theorem ok6_31 : checkStart 6 (43,61,46) [(61,1),(43,0),(43,1),(27,1),(11,0),(11,0),(33,0),(43,0),(43,1),(42,0),(9,0),(9,0),(35,0)] = some [] := by decide +kernel
theorem ok6_32 : checkStart 6 (43,61,62) [(61,1),(62,0),(43,0),(43,0),(62,0),(43,0),(43,0)] = some [] := by decide +kernel
theorem ok6_33 : checkStart 6 (59,13,14) [(59,2),(13,2)] = some [] := by decide +kernel
theorem ok6_34 : checkStart 6 (59,13,30) [(59,2),(13,2)] = some [] := by decide +kernel
theorem ok6_35 : checkStart 6 (59,13,46) [(59,2),(13,2)] = some [] := by decide +kernel
theorem ok6_36 : checkStart 6 (59,13,62) [(59,2),(13,0)] = some [] := by decide +kernel
theorem ok6_37 : checkStart 6 (59,29,14) [(59,2),(14,2)] = some [] := by decide +kernel
theorem ok6_38 : checkStart 6 (59,29,30) [(59,2),(29,0),(29,2),(28,0),(13,0),(13,0),(17,0),(29,0),(29,2),(28,0),(9,0),(9,0),(21,0)] = some [] := by decide +kernel
theorem ok6_39 : checkStart 6 (59,29,46) [(59,2),(29,0),(13,2),(13,2),(13,2),(17,0),(17,0)] = some [] := by decide +kernel
theorem ok6_40 : checkStart 6 (59,29,62) [(59,2),(62,0),(29,0),(29,0),(62,0),(29,0),(29,0)] = some [] := by decide +kernel
theorem ok6_41 : checkStart 6 (59,45,14) [(59,2),(14,2)] = some [] := by decide +kernel
theorem ok6_42 : checkStart 6 (59,45,30) [(59,2),(30,1),(14,2),(14,2),(14,2),(18,1),(18,1)] = some [] := by decide +kernel
theorem ok6_43 : checkStart 6 (59,45,46) [(59,2),(45,0),(45,2),(29,2),(13,0),(13,0),(33,0),(45,0),(45,2),(44,0),(9,0),(9,0),(37,0)] = some [] := by decide +kernel
theorem ok6_44 : checkStart 6 (59,45,62) [(59,2),(62,0),(45,0),(45,0),(62,0),(45,0),(45,0)] = some [] := by decide +kernel
theorem ok6_45 : checkStart 6 (59,61,14) [(59,2),(14,1)] = some [] := by decide +kernel
theorem ok6_46 : checkStart 6 (59,61,30) [(59,2),(61,1),(30,1),(30,1),(61,1),(30,1),(30,1)] = some [] := by decide +kernel
theorem ok6_47 : checkStart 6 (59,61,46) [(59,2),(61,1),(46,1),(46,1),(61,1),(46,1),(46,1)] = some [] := by decide +kernel
theorem ok6_48 : checkStart 6 (59,61,62) [(59,2),(61,1),(59,1),(62,1),(30,1),(62,1),(46,1),(61,1),(62,1),(30,1),(59,1),(62,1),(42,1),(61,1),(62,1),(26,1),(62,1),(26,1),(59,1)] = some [] := by decide +kernel
end Dpt
