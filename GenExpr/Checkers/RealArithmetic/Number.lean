module

/-! Exact real and complex numbers and certified enclosures, implemented by FLINT. -/

namespace RealArithmetic
public section

private opaque NumberImpl : NonemptyType := ⟨Unit, ⟨()⟩⟩
def Number : Type := NumberImpl.type
instance : Nonempty Number := NumberImpl.property

@[extern "leanify_ra_init"] private opaque init : IO Unit
initialize init

@[extern "leanify_ra_integer"] private opaque integerLit (s : @& String) : Number

def integer (v : Int) : Number := integerLit (toString v)

@[extern "leanify_ra_const"] opaque constant (key : @& String) (precision : UInt32) : Option Number

@[extern "leanify_ra_unary"] opaque unary (key : @& String) (a : @& Number)
    (precision : UInt32) : Option Number

@[extern "leanify_ra_binary"] opaque binary (key : @& String) (a b : @& Number)
    (precision : UInt32) : Option Number

@[extern "leanify_ra_hypergeometric"] opaque hypergeometric (a b c z : @& Number)
    (precision : UInt32) : Option Number

@[extern "leanify_ra_int_string"] private opaque intString (a : @& Number) : Option String

def Number.toInt? (a : Number) : Option Int := (intString a).bind String.toInt?

/-- `0` means equal, `1` means smaller, `2` means larger, and `3` means undecided.
Ordered comparisons require real values. -/
@[extern "leanify_ra_compare"] opaque compare (a b : @& Number) : UInt8

/-- `0` means equal, `1` means different, and `2` means undecided. -/
@[extern "leanify_ra_equal"] opaque equal (a b : @& Number) : UInt8

end
end RealArithmetic
