/-
  Sched/TableCheck.lean -- the kernel checks the table slice by slice.
-/
import Sched.Entry
namespace Sched

set_option maxRecDepth 1000000 in
theorem slice11_0 : tableOk 1 (((rgs 0 4).drop 0).take 230) table11_0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem slice12_0 : tableOk 1 (((rgs 0 6).drop 0).take 230) table12_0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem slice21_0 : tableOk 2 (((rgs 0 6).drop 0).take 230) table21_0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem slice22_0 : tableOk 2 (((rgs 0 8).drop 0).take 230) table22_0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem slice22_1 : tableOk 2 (((rgs 0 8).drop 230).take 230) table22_1 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem slice22_2 : tableOk 2 (((rgs 0 8).drop 460).take 230) table22_2 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem slice22_3 : tableOk 2 (((rgs 0 8).drop 690).take 230) table22_3 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem slice22_4 : tableOk 2 (((rgs 0 8).drop 920).take 230) table22_4 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem slice22_5 : tableOk 2 (((rgs 0 8).drop 1150).take 230) table22_5 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem slice22_6 : tableOk 2 (((rgs 0 8).drop 1380).take 230) table22_6 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem slice22_7 : tableOk 2 (((rgs 0 8).drop 1610).take 230) table22_7 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem slice22_8 : tableOk 2 (((rgs 0 8).drop 1840).take 230) table22_8 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem slice22_9 : tableOk 2 (((rgs 0 8).drop 2070).take 230) table22_9 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem slice22_10 : tableOk 2 (((rgs 0 8).drop 2300).take 230) table22_10 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem slice22_11 : tableOk 2 (((rgs 0 8).drop 2530).take 230) table22_11 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem slice22_12 : tableOk 2 (((rgs 0 8).drop 2760).take 230) table22_12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem slice22_13 : tableOk 2 (((rgs 0 8).drop 2990).take 230) table22_13 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem slice22_14 : tableOk 2 (((rgs 0 8).drop 3220).take 230) table22_14 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem slice22_15 : tableOk 2 (((rgs 0 8).drop 3450).take 230) table22_15 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem slice22_16 : tableOk 2 (((rgs 0 8).drop 3680).take 230) table22_16 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem slice22_17 : tableOk 2 (((rgs 0 8).drop 3910).take 230) table22_17 = true := by decide +kernel

end Sched
