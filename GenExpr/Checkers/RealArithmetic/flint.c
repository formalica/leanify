#include <lean/lean.h>
#include <flint/acb.h>
#include <flint/acb_hypgeom.h>
#include <flint/arith.h>
#include <flint/fmpq.h>
#include <flint/partitions.h>
#include <flint/qqbar.h>
#include <flint/ulong_extras.h>
#include <string.h>

typedef struct {
    int exact;
    int multiple_of_pi;
    qqbar_t algebraic;
    fmpq_t pi_factor;
    acb_t enclosure;
} Number;

static lean_external_class *number_class;

static void finalize_number(void *ptr) {
    Number *n = ptr;
    qqbar_clear(n->algebraic);
    fmpq_clear(n->pi_factor);
    acb_clear(n->enclosure);
    flint_free(n);
}

static void foreach_number(void *ptr, b_lean_obj_arg f) {
    (void)ptr;
    (void)f;
}

LEAN_EXPORT lean_obj_res leanify_ra_init(b_lean_obj_arg world) {
    (void)world;
    if (!number_class)
        number_class = lean_register_external_class(finalize_number, foreach_number);
    return lean_io_result_mk_ok(lean_box(0));
}

static Number *new_number(void) {
    Number *n = flint_malloc(sizeof(Number));
    n->exact = 1;
    n->multiple_of_pi = 0;
    qqbar_init(n->algebraic);
    fmpq_init(n->pi_factor);
    acb_init(n->enclosure);
    return n;
}

static lean_obj_res some(lean_obj_arg value) {
    lean_object *out = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(out, 0, value);
    return out;
}

static lean_obj_res finish(Number *n, int known) {
    if (!known || (!n->exact && !acb_is_finite(n->enclosure))) {
        finalize_number(n);
        return lean_box(0);
    }
    return some(lean_alloc_external(number_class, n));
}

static void enclosure(acb_t a, const Number *n, slong prec) {
    if (n->exact) qqbar_get_acb(a, n->algebraic, prec);
    else acb_set(a, n->enclosure);
}

static int is_key(const char *key, const char *s) { return strcmp(key, s) == 0; }

static void set_pi_multiple(Number *n, slong prec) {
    if (fmpq_is_zero(n->pi_factor)) {
        qqbar_zero(n->algebraic);
        return;
    }
    n->exact = 0;
    n->multiple_of_pi = 1;
    arb_ptr re = acb_realref(n->enclosure);
    arb_set_fmpq(re, n->pi_factor, prec);
    arb_t pi;
    arb_init(pi);
    arb_const_pi(pi, prec);
    arb_mul(re, re, pi, prec);
    arb_clear(pi);
}

LEAN_EXPORT lean_obj_res leanify_ra_integer(b_lean_obj_arg s) {
    Number *n = new_number();
    fmpz_t i;
    fmpz_init(i);
    fmpz_set_str(i, lean_string_cstr(s), 10);
    qqbar_set_fmpz(n->algebraic, i);
    fmpz_clear(i);
    return lean_alloc_external(number_class, n);
}

LEAN_EXPORT lean_obj_res leanify_ra_const(b_lean_obj_arg k, uint32_t prec) {
    const char *key = lean_string_cstr(k);
    Number *n = new_number();
    if (is_key(key, "i")) {
        qqbar_i(n->algebraic);
        return finish(n, 1);
    }
    if (is_key(key, "pi")) {
        fmpq_one(n->pi_factor);
        set_pi_multiple(n, prec);
        return finish(n, 1);
    }
    n->exact = 0;
    if (is_key(key, "e")) arb_const_e(acb_realref(n->enclosure), prec);
    else if (is_key(key, "EulerGamma")) arb_const_euler(acb_realref(n->enclosure), prec);
    else return finish(n, 0);
    return finish(n, 1);
}

/* Exact integer results from rounding. An enclosure touching two possible answers is unknown. */
static int rounded(Number *out, const Number *a, const char *key, slong prec) {
    fmpz_t z;
    fmpz_init(z);
    int ceil = is_key(key, "ceil") || is_key(key, "natCeil");
    int nat = is_key(key, "natCeil") || is_key(key, "natFloor");
    int round = is_key(key, "round");
    int ok = 0;
    if (a->exact && qqbar_is_real(a->algebraic)) {
        if (round) {
            fmpq_t half;
            fmpq_init(half);
            fmpq_set_si(half, 1, 2);
            qqbar_set_fmpq(out->algebraic, half);
            qqbar_add(out->algebraic, a->algebraic, out->algebraic);
            qqbar_floor(z, out->algebraic);
            fmpq_clear(half);
        } else if (ceil) qqbar_ceil(z, a->algebraic);
        else qqbar_floor(z, a->algebraic);
        ok = 1;
    } else if (!a->exact && acb_is_real(a->enclosure)) {
        arb_ptr v = acb_realref(out->enclosure);
        arb_srcptr input = acb_realref(a->enclosure);
        if (round) {
            arb_one(v);
            arb_mul_2exp_si(v, v, -1);
            arb_add(v, input, v, prec);
            input = v;
        }
        if (ceil) arb_ceil(v, input, prec);
        else arb_floor(v, input, prec);
        ok = arb_is_exact(v) && arb_get_unique_fmpz(z, v);
    }
    if (ok) {
        if (nat && fmpz_sgn(z) < 0) fmpz_zero(z);
        qqbar_set_fmpz(out->algebraic, z);
    }
    fmpz_clear(z);
    return ok;
}

typedef void (*complex_unary)(acb_t, const acb_t, slong);
static const struct { const char *name; complex_unary fn; } complex_functions[] = {
    {"exp", acb_exp}, {"log", acb_log}, {"sin", acb_sin}, {"cos", acb_cos}, {"tan", acb_tan},
    {"asin", acb_asin}, {"acos", acb_acos}, {"atan", acb_atan},
    {"sinh", acb_sinh}, {"cosh", acb_cosh}, {"tanh", acb_tanh},
    {"asinh", acb_asinh}, {"acosh", acb_acosh}, {"atanh", acb_atanh},
    {"gamma", acb_gamma}, {"digamma", acb_digamma}, {"zeta", acb_zeta}
};

LEAN_EXPORT lean_obj_res leanify_ra_unary(b_lean_obj_arg k, b_lean_obj_arg x, uint32_t prec) {
    const char *key = lean_string_cstr(k);
    const Number *a = lean_get_external_data(x);
    Number *out = new_number();
    if (is_key(key, "floor") || is_key(key, "natFloor") || is_key(key, "ceil") ||
        is_key(key, "natCeil") || is_key(key, "round"))
        return finish(out, rounded(out, a, key, prec));
    if (a->multiple_of_pi) {
        if (is_key(key, "realOnly") || is_key(key, "re") || is_key(key, "conj") ||
            is_key(key, "neg") || is_key(key, "abs")) {
            if (is_key(key, "neg")) fmpq_neg(out->pi_factor, a->pi_factor);
            else if (is_key(key, "abs")) fmpq_abs(out->pi_factor, a->pi_factor);
            else fmpq_set(out->pi_factor, a->pi_factor);
            set_pi_multiple(out, prec);
            return finish(out, 1);
        }
        if ((is_key(key, "sin") || is_key(key, "cos") || is_key(key, "tan")) &&
            fmpz_cmp_ui(fmpq_denref(a->pi_factor), 32) <= 0) {
            ulong q = fmpz_get_ui(fmpq_denref(a->pi_factor));
            slong p = (slong) fmpz_fdiv_ui(fmpq_numref(a->pi_factor), 2 * q);
            if (is_key(key, "cos")) qqbar_cos_pi(out->algebraic, p, q);
            else if (is_key(key, "sin")) qqbar_sin_pi(out->algebraic, p, q);
            else if (!qqbar_tan_pi(out->algebraic, p, q)) qqbar_zero(out->algebraic);
            return finish(out, 1);
        }
    }
    if (a->exact) {
        if (is_key(key, "neg")) qqbar_neg(out->algebraic, a->algebraic);
        else if (is_key(key, "abs")) qqbar_abs(out->algebraic, a->algebraic);
        else if (is_key(key, "conj")) qqbar_conj(out->algebraic, a->algebraic);
        else if (is_key(key, "re")) qqbar_re(out->algebraic, a->algebraic);
        else if (is_key(key, "im")) qqbar_im(out->algebraic, a->algebraic);
        else if (is_key(key, "sign") && qqbar_is_real(a->algebraic))
            qqbar_set_si(out->algebraic, qqbar_sgn_re(a->algebraic));
        else if ((is_key(key, "sqrt") || is_key(key, "realSqrt")) &&
                 qqbar_degree(a->algebraic) <= 16) {
            if (is_key(key, "realSqrt") && qqbar_sgn_re(a->algebraic) < 0)
                qqbar_zero(out->algebraic);
            else qqbar_sqrt(out->algebraic, a->algebraic);
        } else if ((is_key(key, "num") || is_key(key, "den")) && qqbar_is_rational(a->algebraic)) {
            fmpq_t q;
            fmpq_init(q);
            qqbar_get_fmpq(q, a->algebraic);
            qqbar_set_fmpz(out->algebraic, is_key(key, "num") ? fmpq_numref(q) : fmpq_denref(q));
            fmpq_clear(q);
        } else if ((is_key(key, "prime") || is_key(key, "nextprime") || is_key(key, "primeCount")) &&
                   qqbar_is_integer(a->algebraic)) {
            fmpz_t n;
            fmpz_init(n);
            qqbar_get_fmpz(n, a->algebraic);
            ulong limit = is_key(key, "prime") ? 200000 : 100000000;
            int ok = fmpz_sgn(n) >= 0 && fmpz_cmp_ui(n, limit) <= 0;
            if (ok) {
                ulong k = fmpz_get_ui(n);
                ulong ans = is_key(key, "prime") ? n_nth_prime(k == 0 ? 1 : k) :
                    is_key(key, "nextprime") ? n_nextprime(k, 1) : n_prime_pi(k);
                fmpz_set_ui(n, ans);
                qqbar_set_fmpz(out->algebraic, n);
            }
            fmpz_clear(n);
            return finish(out, ok);
        } else if (is_key(key, "realOnly") && qqbar_is_real(a->algebraic))
            qqbar_set(out->algebraic, a->algebraic);
        else if ((is_key(key, "bernoulli") || is_key(key, "harmonic") || is_key(key, "partition") ||
                  is_key(key, "bell")) && qqbar_is_integer(a->algebraic)) {
            fmpz_t n;
            fmpz_init(n);
            qqbar_get_fmpz(n, a->algebraic);
            int ok = fmpz_sgn(n) >= 0 && fmpz_cmp_ui(n, 2048) <= 0;
            if (ok) {
                ulong k = fmpz_get_ui(n);
                if (is_key(key, "partition") || is_key(key, "bell")) {
                    if (is_key(key, "partition")) partitions_fmpz_ui(n, k);
                    else arith_bell_number(n, k);
                    qqbar_set_fmpz(out->algebraic, n);
                } else {
                    fmpq_t q;
                    fmpq_init(q);
                    if (is_key(key, "harmonic")) arith_harmonic_number(q, k);
                    else arith_bernoulli_number(q, k);
                    qqbar_set_fmpq(out->algebraic, q);
                    fmpq_clear(q);
                }
            }
            fmpz_clear(n);
            return finish(out, ok);
        } else goto approximate;
        return finish(out, 1);
    }
approximate:
    out->exact = 0;
    acb_t v;
    acb_init(v);
    enclosure(v, a, prec);
    int ok = 1;
    if (is_key(key, "neg")) acb_neg(out->enclosure, v);
    else if (is_key(key, "abs")) acb_abs(acb_realref(out->enclosure), v, prec);
    else if (is_key(key, "conj")) acb_conj(out->enclosure, v);
    else if (is_key(key, "re")) arb_set(acb_realref(out->enclosure), acb_realref(v));
    else if (is_key(key, "im")) arb_set(acb_realref(out->enclosure), acb_imagref(v));
    else if (is_key(key, "arg")) acb_arg(acb_realref(out->enclosure), v, prec);
    else if (is_key(key, "realOnly") && acb_is_real(v)) acb_set(out->enclosure, v);
    else if (is_key(key, "sqrt")) acb_sqrt(out->enclosure, v, prec);
    else if (is_key(key, "realSqrt") && acb_is_real(v))
        arb_sqrtpos(acb_realref(out->enclosure), acb_realref(v), prec);
    else if (is_key(key, "realLog") && acb_is_real(v)) {
        arb_abs(acb_realref(out->enclosure), acb_realref(v));
        if (!arb_is_zero(acb_realref(out->enclosure)))
            arb_log(acb_realref(out->enclosure), acb_realref(out->enclosure), prec);
    } else if (is_key(key, "realGamma") && acb_is_real(v))
        arb_gamma(acb_realref(out->enclosure), acb_realref(v), prec);
    else if (is_key(key, "realZeta") && acb_is_real(v)) {
        acb_zeta(out->enclosure, v, prec);
        arb_zero(acb_imagref(out->enclosure));
    } else {
        ok = 0;
        for (size_t i = 0; i < sizeof complex_functions / sizeof *complex_functions; i++) {
            if (is_key(key, complex_functions[i].name)) {
                complex_functions[i].fn(out->enclosure, v, prec);
                ok = 1;
                break;
            }
        }
    }
    acb_clear(v);
    return finish(out, ok);
}

/* Lean's integer quotient and remainder are Euclidean, even with a negative divisor. */
static int integer_binary(Number *out, const Number *a, const Number *b, const char *key) {
    if (!a->exact || !b->exact || !qqbar_is_integer(a->algebraic) || !qqbar_is_integer(b->algebraic))
        return 0;
    fmpz_t x, y, q;
    fmpz_init(x); fmpz_init(y); fmpz_init(q);
    qqbar_get_fmpz(x, a->algebraic);
    qqbar_get_fmpz(y, b->algebraic);
    int ok = 1;
    if (is_key(key, "choose") || is_key(key, "stirlingFirst") || is_key(key, "stirlingSigned") ||
        is_key(key, "stirlingSecond")) {
        if (fmpz_sgn(x) < 0 || fmpz_sgn(y) < 0 || fmpz_cmp_ui(x, 200000) > 0 ||
            fmpz_cmp_ui(y, 200000) > 0) ok = 0;
        else if (fmpz_cmp(y, x) <= 0) {
            ulong n = fmpz_get_ui(x), k = fmpz_get_ui(y);
            if (is_key(key, "choose")) fmpz_bin_uiui(q, n, k);
            else if (n > 2048) ok = 0;
            else if (is_key(key, "stirlingFirst")) arith_stirling_number_1u(q, n, k);
            else if (is_key(key, "stirlingSigned")) arith_stirling_number_1(q, n, k);
            else arith_stirling_number_2(q, n, k);
        }
    } else if (is_key(key, "mod")) {
        if (fmpz_is_zero(y)) fmpz_set(q, x);
        else {
            fmpz_abs(y, y);
            fmpz_mod(q, x, y);
        }
    } else if (fmpz_sgn(y) > 0) fmpz_fdiv_q(q, x, y);
    else if (fmpz_sgn(y) < 0) fmpz_cdiv_q(q, x, y);
    qqbar_set_fmpz(out->algebraic, q);
    fmpz_clear(x); fmpz_clear(y); fmpz_clear(q);
    return ok;
}

static int pi_binary(Number *out, const Number *a, const Number *b, const char *key, slong prec) {
    if (a->multiple_of_pi && b->multiple_of_pi) {
        if (is_key(key, "div")) {
            fmpq_div(out->pi_factor, a->pi_factor, b->pi_factor);
            qqbar_set_fmpq(out->algebraic, out->pi_factor);
            return 1;
        }
        if (is_key(key, "add")) fmpq_add(out->pi_factor, a->pi_factor, b->pi_factor);
        else if (is_key(key, "sub")) fmpq_sub(out->pi_factor, a->pi_factor, b->pi_factor);
        else return 0;
    } else {
        const Number *pi = a->multiple_of_pi ? a : b;
        const Number *scalar = a->multiple_of_pi ? b : a;
        if (!scalar->exact || !qqbar_is_rational(scalar->algebraic)) return 0;
        if (is_key(key, "mul") || (a->multiple_of_pi && is_key(key, "div"))) {
            qqbar_get_fmpq(out->pi_factor, scalar->algebraic);
            if (is_key(key, "mul")) fmpq_mul(out->pi_factor, out->pi_factor, pi->pi_factor);
            else if (!fmpq_is_zero(out->pi_factor))
                fmpq_div(out->pi_factor, pi->pi_factor, out->pi_factor);
        } else if (qqbar_is_zero(scalar->algebraic) && (is_key(key, "add") || is_key(key, "sub"))) {
            if (b->multiple_of_pi && is_key(key, "sub")) fmpq_neg(out->pi_factor, pi->pi_factor);
            else fmpq_set(out->pi_factor, pi->pi_factor);
        } else return 0;
    }
    set_pi_multiple(out, prec);
    return 1;
}

LEAN_EXPORT lean_obj_res leanify_ra_binary(b_lean_obj_arg k, b_lean_obj_arg x, b_lean_obj_arg y,
                                          uint32_t prec) {
    const char *key = lean_string_cstr(k);
    const Number *a = lean_get_external_data(x), *b = lean_get_external_data(y);
    Number *out = new_number();
    if ((a->multiple_of_pi || b->multiple_of_pi) && pi_binary(out, a, b, key, prec))
        return finish(out, 1);
    if (is_key(key, "ediv") || is_key(key, "mod") || is_key(key, "choose") ||
        is_key(key, "stirlingFirst") || is_key(key, "stirlingSigned") || is_key(key, "stirlingSecond"))
        return finish(out, integer_binary(out, a, b, key));
    if (is_key(key, "logb")) {
        acb_t v,w;
        acb_init(v); acb_init(w);
        enclosure(v,a,prec); enclosure(w,b,prec);
        int ok = acb_is_real(v) && acb_is_real(w);
        if (ok) {
            arb_abs(acb_realref(v), acb_realref(v));
            arb_abs(acb_realref(w), acb_realref(w));
            if (!arb_is_zero(acb_realref(v))) arb_log(acb_realref(v), acb_realref(v), prec);
            if (!arb_is_zero(acb_realref(w))) arb_log(acb_realref(w), acb_realref(w), prec);
            if (!arb_is_zero(acb_realref(v)))
                arb_div(acb_realref(out->enclosure), acb_realref(w), acb_realref(v), prec);
        }
        acb_clear(v); acb_clear(w);
        out->exact = 0;
        return finish(out, ok);
    }
    int is_pow = is_key(key, "pow") || is_key(key, "realPow");
    fmpz_t exponent;
    fmpz_init(exponent);
    int integral_exp = is_pow && b->exact && qqbar_is_integer(b->algebraic);
    if (integral_exp) {
        qqbar_get_fmpz(exponent, b->algebraic);
        /* Keep finite point checks bounded even for nested literal powers. */
        if (fmpz_bits(exponent) > 18 || fmpz_get_ui(exponent) > 200000 ||
            (a->exact && fmpz_get_ui(exponent) > 200000 / (1 + qqbar_height_bits(a->algebraic)))) {
            fmpz_clear(exponent);
            return finish(out, 0);
        }
    }
    if (is_pow && !integral_exp && a->exact && b->exact && qqbar_is_rational(b->algebraic)) {
        fmpq_t power;
        fmpq_init(power);
        qqbar_get_fmpq(power, b->algebraic);
        ulong limit = 200000 / (1 + qqbar_height_bits(a->algebraic));
        int bounded = fmpz_cmp_ui(fmpq_denref(power), 16) <= 0 &&
            qqbar_degree(a->algebraic) * fmpz_get_ui(fmpq_denref(power)) <= 32 &&
            fmpz_bits(fmpq_numref(power)) <= 13 &&
            fmpz_get_ui(fmpq_numref(power)) <= FLINT_MIN(4096, limit);
        if (bounded) {
            if (qqbar_is_zero(a->algebraic)) qqbar_zero(out->algebraic);
            else qqbar_pow_fmpq(out->algebraic, a->algebraic, power);
            if (is_key(key, "realPow")) qqbar_re(out->algebraic, out->algebraic);
        }
        fmpq_clear(power);
        if (bounded) {
            fmpz_clear(exponent);
            return finish(out, 1);
        }
    }
    int exact = 0;
    if (is_key(key, "div") && b->exact && qqbar_is_zero(b->algebraic)) exact = 1;
    else if (a->exact && b->exact && qqbar_degree(a->algebraic) * qqbar_degree(b->algebraic) <= 64) {
        exact = 1;
        if (is_key(key, "add")) qqbar_add(out->algebraic, a->algebraic, b->algebraic);
        else if (is_key(key, "sub") || is_key(key, "natSub")) {
            qqbar_sub(out->algebraic, a->algebraic, b->algebraic);
            if (is_key(key, "natSub") && qqbar_sgn_re(out->algebraic) < 0) qqbar_zero(out->algebraic);
        } else if (is_key(key, "mul")) qqbar_mul(out->algebraic, a->algebraic, b->algebraic);
        else if (is_key(key, "div")) qqbar_div(out->algebraic, a->algebraic, b->algebraic);
        else if (integral_exp) {
            if (qqbar_is_zero(a->algebraic) && fmpz_sgn(exponent) < 0) qqbar_zero(out->algebraic);
            else qqbar_pow_fmpz(out->algebraic, a->algebraic, exponent);
        } else exact = 0;
    }
    if (exact) {
        fmpz_clear(exponent);
        return finish(out, 1);
    }
    acb_t v,w;
    acb_init(v); acb_init(w);
    enclosure(v, a, prec); enclosure(w, b, prec);
    out->exact = 0;
    int ok = 1;
    if (is_key(key, "add")) acb_add(out->enclosure, v, w, prec);
    else if (is_key(key, "sub")) acb_sub(out->enclosure, v, w, prec);
    else if (is_key(key, "mul")) acb_mul(out->enclosure, v, w, prec);
    else if (is_key(key, "div")) acb_div(out->enclosure, v, w, prec);
    else if (integral_exp) acb_pow_fmpz(out->enclosure, v, exponent, prec);
    else if (is_pow) {
        acb_pow(out->enclosure, v, w, prec);
        if (is_key(key, "realPow")) arb_zero(acb_imagref(out->enclosure));
    } else if (is_key(key, "besselJ")) {
        if (acb_is_zero(w) && !acb_contains_zero(v)) acb_zero(out->enclosure);
        else acb_hypgeom_bessel_j(out->enclosure, v, w, prec);
    }
    else ok = 0;
    acb_clear(v); acb_clear(w); fmpz_clear(exponent);
    return finish(out, ok);
}

LEAN_EXPORT lean_obj_res leanify_ra_hypergeometric(b_lean_obj_arg a, b_lean_obj_arg b,
        b_lean_obj_arg c, b_lean_obj_arg z, uint32_t prec) {
    Number *out = new_number();
    acb_t aa, bb, cc, zz;
    arb_t abs_z, one;
    acb_init(aa); acb_init(bb); acb_init(cc); acb_init(zz);
    arb_init(abs_z); arb_init(one);
    enclosure(aa, lean_get_external_data(a), prec);
    enclosure(bb, lean_get_external_data(b), prec);
    enclosure(cc, lean_get_external_data(c), prec);
    enclosure(zz, lean_get_external_data(z), prec);
    acb_abs(abs_z, zz, prec);
    arb_one(one);
    /* Lean defines the series. The analytic continuation beyond its disk is different. */
    int inside = arb_lt(abs_z, one);
    if (inside) acb_hypgeom_2f1(out->enclosure, aa, bb, cc, zz, 0, prec);
    arb_clear(abs_z); arb_clear(one);
    acb_clear(aa); acb_clear(bb); acb_clear(cc); acb_clear(zz);
    out->exact = 0;
    return finish(out, inside);
}

LEAN_EXPORT lean_obj_res leanify_ra_int_string(b_lean_obj_arg x) {
    const Number *a = lean_get_external_data(x);
    fmpz_t v;
    fmpz_init(v);
    int ok = a->exact && qqbar_is_integer(a->algebraic);
    if (ok) qqbar_get_fmpz(v, a->algebraic);
    else if (!a->exact && acb_is_exact(a->enclosure)) ok = acb_get_unique_fmpz(v, a->enclosure);
    lean_obj_res r = lean_box(0);
    if (ok) {
        char *s = fmpz_get_str(NULL, 10, v);
        r = some(lean_mk_string(s));
        flint_free(s);
    }
    fmpz_clear(v);
    return r;
}

LEAN_EXPORT uint8_t leanify_ra_equal(b_lean_obj_arg x, b_lean_obj_arg y) {
    const Number *a = lean_get_external_data(x), *b = lean_get_external_data(y);
    if (a->exact && b->exact) return qqbar_equal(a->algebraic, b->algebraic) ? 0 : 1;
    acb_t v,w;
    acb_init(v); acb_init(w);
    enclosure(v, a, 256); enclosure(w, b, 256);
    uint8_t out = !acb_overlaps(v,w) ? 1 : (acb_is_exact(v) && acb_is_exact(w) ? 0 : 2);
    acb_clear(v); acb_clear(w);
    return out;
}

LEAN_EXPORT uint8_t leanify_ra_compare(b_lean_obj_arg x, b_lean_obj_arg y) {
    const Number *a = lean_get_external_data(x), *b = lean_get_external_data(y);
    if (a->exact && b->exact && qqbar_is_real(a->algebraic) && qqbar_is_real(b->algebraic)) {
        int c = qqbar_cmp_re(a->algebraic, b->algebraic);
        return c < 0 ? 1 : c > 0 ? 2 : 0;
    }
    acb_t v,w;
    acb_init(v); acb_init(w);
    enclosure(v, a, 256); enclosure(w, b, 256);
    uint8_t out = 3;
    if (acb_is_real(v) && acb_is_real(w)) {
        if (arb_lt(acb_realref(v), acb_realref(w))) out = 1;
        else if (arb_gt(acb_realref(v), acb_realref(w))) out = 2;
        else if (acb_is_exact(v) && acb_is_exact(w) && acb_equal(v,w)) out = 0;
    }
    acb_clear(v); acb_clear(w);
    return out;
}
