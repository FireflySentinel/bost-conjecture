module

public import Bost.RealComplex.NonUnitalClass
public import Bost.Criterion.Haar.RealificationAssembly

@[expose] public noncomputable section

namespace Bost.RealComplex

universe w

def kScalarComparison : Bost.Criterion.Haar.KScalarComparison.{w} where
  equiv D := fun [_] [_] [_] [_] [_] => nonUnitalEquiv D 0
  natural D _ := fun [_] [_] [_] [_] [_] [_] [_] [_] [_] [_] f g hfg hf hg x =>
    nonUnitalEquiv_natural D 0 f g hf hg hfg x
  idempotent D := fun [_] [_] [_] [_] [_] p hp => nonUnitalEquiv_idempotent D p hp

end Bost.RealComplex
