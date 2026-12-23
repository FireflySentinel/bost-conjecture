module

public import Bost.An.Transfer
public import Bost.An.Rows.Regular
public import Bost.An.Rows.TestVector
public import Bost.An.Ops

@[expose] public section

noncomputable section
namespace Bost.An
open Rows Rows.Scale

theorem rangeIdentities : RangeIdentities := by
  intro H _ L a M ε N d V _ _ _ τ q hi hq
  have hR := d.represents (p:=q) τ hq long_r
  have hS := d.represents (p:=q) τ hq long_s
  exact hR.identities hS hq (hS.actsS hq) (hR.testVector hq hi)

theorem transfer (H : Type*) [Group H] (L : WordLen H) : TransferStatement L :=
  transfer_of_identities rangeIdentities H L

end Bost.An
