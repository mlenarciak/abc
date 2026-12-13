"""Replay the numerical checks accompanying the arithmetic notes.

Requires Python 3.11+, NumPy, C17 and C++17 compilers and PARI/GP 2.15+.
"""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import shutil
import subprocess
import sys


def main():
    directory = Path(__file__).resolve().parent
    gp = os.environ.get("GP") or shutil.which("gp")
    if not gp:
        sys.exit("Install PARI/GP or set GP to the path of its executable.")
    env = dict(os.environ, GP=gp)
    version = subprocess.run([gp, "--version-short"], capture_output=True, text=True, check=True)
    print(f"PARI/GP {(version.stdout or version.stderr).strip()}", flush=True)
    sentinel = "REPLAY COMPLETE"
    gp_checks = ("ramified_twist", "twist_congruences", "oldforms", "pell_units",
                 "mordell_conductors", "squarefree_degree", "semistable_primes", "frey_hall", "brandt_575",
                 "benchmark_selmer_local", "benchmark_redei", "benchmark_base_change", "tamagawa_shifts",
                 "cm_odd_torsion", "inert_euler_factors", "moving_primes", "moving_square_primes",
                 "odd_quartic_multiples", "first_linear_primes", "prescribed_first_hits", "moving_ring",
                 "two_twist_local", "benchmark_sparse_digits", "benchmark_real_coordinate_conic",
                 "benchmark_frey_degree", "benchmark_digit_curves", "benchmark_thirteen_words",
                 "benchmark_trace_exterior", "benchmark_prime_483", "benchmark_nonalternating_control",
                 "benchmark_kernel_class_group", "benchmark_483_planted_shifts", "benchmark_composite_orders",
                 "benchmark_pell_torus_orders", "pell_quartic", "pell_supported",
                 "pell_descending", "pell_conductor", "exterior_norm", "trace_conductor",
                 "benchmark_class_order", "trinomial_cover", "trinomial_moving", "trinomial_precision",
                 "trinomial_kummer", "weighted_endpoint", "frobenius_power_products")

    def run_gp(name):
        # GP may continue after an error and return status 0. Check stderr and the final sentinel.
        script = (directory / f"{name}.gp").read_text()
        result = subprocess.run([gp, "-fq", "-s", "256M"], input=script + f'\nprint("{sentinel}");\n',
                                text=True, capture_output=True, env=env)
        if result.returncode or result.stderr.strip() or not result.stdout.endswith(sentinel + "\n"):
            sys.exit(f"{name} failed\n{result.stdout}{result.stderr}")
        report = result.stdout.removesuffix(sentinel + "\n").rstrip()
        return report + "\n"

    python_checks = ("quartic_polarizations", "prime_support", "benchmark_orders", "split_prime_laplacian",
                 "split_prime_rectangles", "first_mirror_depth", "gaussian_prime_square",
                 "benchmark_support_sieve", "benchmark_row_gaps", "benchmark_pell_periods",
                 "benchmark_sparse_positions", "benchmark_pell_orientations", "gaussian_unit_shifts",
                 "benchmark_first_pell_remainder", "benchmark_middle_continuant", "benchmark_shared_words",
                 "benchmark_trace_fibers", "benchmark_trace_483", "benchmark_appell_words",
                 "benchmark_appell_fibers", "benchmark_exterior_units", "benchmark_trace_reciprocity",
                 "benchmark_trace_axis", "benchmark_trace_739_disks", "benchmark_trace_annulus",
                 "benchmark_kernel_483", "benchmark_lift_lattices", "benchmark_weighted_lifts",
                 "benchmark_739_exterior", "benchmark_483_prime_models", "benchmark_paired_returns",
                 "benchmark_739_kernel", "benchmark_trace_quartic_splitting", "benchmark_483_gaussian_controls",
                 "benchmark_483_chebyshev", "benchmark_483_integer_shifts", "benchmark_483_unrestricted_intervals",
                 "benchmark_483_seventh_power", "benchmark_483_quartic_kernel", "benchmark_739_root_characters",
                 "benchmark_739_surviving_orientations", "benchmark_cofactor_directions", "benchmark_normalized_returns",
                 "pell_quartic", "split_character_matrix", "quadratic_norm_gap", "endpoint_quartic_gcd",
                 "endpoint_sparse_multiples", "supported_trace_roots", "pell_boundary",
                 "endpoint_squareclasses", "two_norms", "fixed_twist_support", "band_mass",
                 "cofactor_lifting", "twisted_half_height", "pasten_square_obstruction", "pasten_odd_full",
                 "two_coordinate_cover", "exterior_norm", "moving_jet_mass",
                 "gaussian_allocation", "short_progressions", "mean_elliptic_gcd",
                 "power_progressions", "hermitian_orbit", "power_grid",
                 "sparse_counts", "uniform_digits",
                 "gaussian_projections", "interpolation_digits", "five_digits",
                 "trace_determinant", "trace_layers", "trace_quadratic", "trace_four_rank",
                 "benchmark_log_lattice", "one_summand_check", "trinomial_parameters",
                 "trinomial_binary_grid", "projective_kummer",
                 "fractional_interpolation_check", "triangular_interpolation_check",
                 "exponent_phases", "shell_rank_check", "shell_constants",
                 "enlarged_shell_check", "two_parameter_rounding",
                 "two_side_powers", "stepped_grid_test",
                 "resonance_transfer_check", "resonance_minorant_check",
                 "fermat_base_bound", "simultaneous_order_product",
                 "fixed_exponent_count",
                 "character_jet_interpolation",
                 "linear_coefficient_bound",
                 "centered_jets",
                 "mean_power_products",
                 "largest_prime_binary",
                 "primitive_progressions",
                 "centered_deformation",
                 "neighbor_orders",
                 "order_covers",
                 "prime_sumset",
                 "midpoint_index", "two_divisibilities",
                 "sparse_congruences", "cluster_order_mass",
                 "separated_algebraic_series",
                 "multiscale_transport", "algebraic_transport_jets",
                 "sparse_power_saving", "two_three_squares",
                 "corner_paths",
                 "grid_families",
                 "almost_sparse_units", "sparse_approximation",
                 "contact_polygon",
                 "two_scales_gini",
                 "interior_residue", "interior_endpoint",
                 "weighted_endpoint", "shifted_powers",
                 "floor_gcd")

    def run_python(name):
        result = subprocess.run([sys.executable, "-B", str(directory / f"{name}.py")],
                                env=env, text=True, capture_output=True)
        if result.returncode or result.stderr.strip():
            sys.exit(f"{name} failed\n{result.stdout}{result.stderr}")
        return result.stdout

    try:
        workers = int(os.environ.get("ARITHMETIC_WORKERS", "1"))
        if workers < 1:
            raise ValueError
    except ValueError:
        sys.exit("ARITHMETIC_WORKERS must be a positive integer.")
    if sys.flags.optimize or env.get("PYTHONOPTIMIZE", "") not in ("", "0"):
        sys.exit("Replay requires Python assertions. Disable optimization and unset PYTHONOPTIMIZE.")
    # Keep GP and Python entries distinct even when they have the same stem.
    tasks = [(run_gp, name) for name in gp_checks] + [(run_python, name) for name in python_checks]
    if workers == 1:
        for run, name in tasks:
            print(f"\n[{name}]", flush=True)
            print(run(name), end="", flush=True)
    else:
        # Start the largest sieves and matrix early. The report always uses catalog order.
        long_runs = {"trace_four_rank", "benchmark_appell_fibers", "benchmark_composite_orders",
                     "benchmark_trace_483", "benchmark_739_kernel", "benchmark_trace_fibers"}
        priority = sorted(range(len(tasks)), key=lambda i: tasks[i][1] not in long_runs)
        with ThreadPoolExecutor(max_workers=workers) as pool:
            jobs = {i: pool.submit(tasks[i][0], tasks[i][1]) for i in priority}
            for i, (_, name) in enumerate(tasks):
                print(f"\n[{name}]", flush=True)
                print(jobs[i].result(), end="", flush=True)
    print(f"\nAll {len(gp_checks) + len(python_checks)} arithmetic checks passed.", flush=True)


if __name__ == "__main__":
    main()
