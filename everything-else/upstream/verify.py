"""Check all endpoints on one toolchain, offline after installing the dependencies."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from pathlib import Path

HERE = Path(__file__).resolve().parent
OAI = "0a7d702ba75db81ba09de7600adeefcd637588c1"
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"
LEAN = "5045d0056413266e57c625dcd7c365b10e377c52"
OAI_DIGEST = "b2e8f2df43d878f974eaa1faca3feae47ea7c9bf9192e7f12ac4ef7a9cae49ab"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
MANIFEST = "31eb69113234a8b7076d18f465242d114cb96c81f0b42c7e46a06112b72a65e7"
# The digit schedules reuse modules of --advances. An identically named
# module can have different contents, so select a source by the exact
# SHA-256 in the requested manifest. No patching of either checkout.
SUPPLEMENTS = {
    "records": (
        "ABCRecords", 659, 519, "e2a5d02ae6715a3f9f6b57c712b533816a6a1459d0a5eb434e7c4785afac1e4a",
        ("records",),
    ),
    "rigidity": (
        "AuditRigidity", 24, 13, "ca0518c28ea61a30ebeca8cda3665c2178e4d2fd9338ebe28692e99d47bf6944",
        ("rigidity", "filiform",),
    ),
    "packing": (
        "AuditQuartic", 66, 0, "620d01e79b498d5a4141d19387b6b4edee7e201112a84ebf401396d052be3fc7",
        ("packing",),
    ),
    "jet": (
        "ABCJet", 666, 515, "f8c27d458e0c064a518b6a1e50abf1546a664083b619f12e91863ec342a21ac6",
        ("jet",),
    ),
    "mixed": (
        "ABCCap", 669, 514, "de110ea302e60bdc460a8273a9fd34a700f68353ee11a24101f8610e991ae306",
        ("mixed", "jet",),
    ),
    "bezout": (
        "ABCBezout", 680, 514, "bded6d4f5f2468147a9df963d2d80a8088b9d05040d355efb493949bed8b1b7b",
        ("bezout", "mixed", "jet",),
    ),
    "widecap": (
        "ABCWideCap", 680, 514, "ee8bc6a273b6fafc89ae103bf28712aca1c71dfb02613ecc89ca59e7cbab68db",
        ("widecap", "bezout", "mixed", "jet",),
    ),
    "filiform": (
        "ABCFiliform", 719, 511, "6b923498fcfc2b485f1df28784c7f3fa69728669900226fdd17d08cac4420998",
        ("filiform", "widecap", "bezout", "mixed", "jet",),
    ),
}
SUPPLEMENT_CHECKS = {
    "ABCRecords": {
        "ABCHeight.Direct.Dyadic.amplify",
        "ABCHeight.Direct.Dyadic.witness",
        "ABCHeight.Direct.Dyadic.bonse",
        "ABCHeight.Direct.Dyadic.power_test",
        "ABCHeight.Direct.Dyadic.start",
        "ABCHeight.Direct.Dyadic.lower",
        "ABCHeight.Direct.Dyadic.finite",
        "ABCHeight.Direct.Dyadic.strict",
        "ABCHeight.Direct.Ties.classify",
        "ABCHeight.Direct.maximizing_score",
        "ABCHeight.Direct.inverse_tail",
        "ABCHeight.Direct.inverse_limit",
        "ABCHeight.Direct.same_quality",
        "ABCHeight.Direct.quality_transcendental",
        "ABCHeight.Direct.unique_quality_record",
        "ABCHeight.Direct.adjusted_irrational",
        "ABCHeight.Direct.adjusted_attained",
        "ABCHeight.Direct.adjusted_transcendental",
        "ABCHeight.Direct.adjusted_unique",
        "ABCHeight.Direct.least_adjusted",
        "ABCHeight.Direct.next_switch",
        "ABCHeight.Direct.locally_finite_switches",
        "ABCHeight.Direct.switch_value",
        "ABCHeight.Direct.exactly_two",
    },
    "AuditRigidity": {
        "ABCHeight.Filiform.Rigidity.center_div",
        "ABCHeight.Filiform.Rigidity.scalar_div",
        "ABCHeight.Filiform.Rigidity.leading_div",
        "ABCHeight.Filiform.Rigidity.forced",
        "ABCHeight.Filiform.Rigidity.digit_count",
        "ABCHeight.Filiform.Rigidity.transversal",
        "ABCHeight.Filiform.Rigidity.orbit_bound",
        "ABCHeight.Filiform.Rigidity.cover",
        "ABCHeight.Filiform.Rigidity.orbit_exact",
    },
    "AuditQuartic": {
        "BrightABC.Quantile.Quartic.covered",
        "BrightABC.Quantile.Quartic.uniform_covered",
        "BrightABC.Quantile.Quartic.sharp",
        "BrightABC.Quantile.Quartic.packing",
        "BrightABC.Quantile.Quartic.extreme",
        "BrightABC.Quantile.Quartic.extreme_67889",
        "BrightABC.Quantile.Quartic.extreme_678891681",
        "BrightABC.Quantile.Quartic.forward",
        "BrightABC.Quantile.Quartic.inverse",
    },
    "ABCFiliform": {
        "ABCHeight.Certified.improved_bezout",
        "ABCHeight.Certified.improved_bezout_exact",
        "ABCHeight.Digits.bezout_range",
        "ABCHeight.Digits.feasible_iff",
        "ABCHeight.Digits.logarithmic_cost",
        "ABCHeight.Filiform.Box.far_match",
        "ABCHeight.Filiform.Hermite.established",
        "ABCHeight.Filiform.Tiny.word",
        "ABCHeight.Filiform.exists_word",
        "ABCHeight.Filiform.packet_spec",
        "ABCHeight.Joint.every_expanded_defect",
        "ABCHeight.Joint.expanded_10",
        "ABCHeight.Joint.expanded_101",
        "ABCHeight.Joint.expanded_11",
        "ABCHeight.Joint.expanded_128",
        "ABCHeight.Joint.expanded_16",
        "ABCHeight.Joint.expanded_64",
        "ABCHeight.Joint.expanded_8",
        "ABCHeight.Joint.expanded_cost_108",
        "ABCHeight.Joint.expanded_cost_13",
        "ABCHeight.Joint.expanded_cost_136",
        "ABCHeight.Joint.expanded_cost_13_ten",
        "ABCHeight.Joint.expanded_cost_14",
        "ABCHeight.Joint.expanded_cost_20",
        "ABCHeight.Joint.expanded_cost_70",
        "ABCHeight.Joint.expanded_gt_107",
        "ABCHeight.Joint.expanded_gt_12",
        "ABCHeight.Joint.expanded_gt_12_ten",
        "ABCHeight.Joint.expanded_gt_13",
        "ABCHeight.Joint.expanded_gt_135",
        "ABCHeight.Joint.expanded_gt_19",
        "ABCHeight.Joint.expanded_gt_69",
        "ABCHeight.Joint.expanded_main",
        "ABCHeight.Joint.expanded_tower",
        "ABCHeight.Joint.improved_bezout",
        "ABCHeight.Joint.improved_bezout_exact",
        "ABCHeight.Joint.quartic_136",
        "ABCHeight.Joint.quartic_136_odd",
        "ABCHeight.Mixed.Row.large_potentials",
        "ABCHeight.Mixed.linear_large",
        "ABCHeight.Mixed.scalar_cost",
        "ABCHeight.Mixed.shared_input",
        "ABCHeight.Mixed.shared_polar",
        "ABCHeight.Shift.Setup.bezout_labels",
        "ABCHeight.Shift.bezout_below",
        "ABCHeight.Shift.bezout_master",
        "ABCHeight.Shift.cost_532",
        "ABCHeight.Shift.cost_66",
        "ABCHeight.Shift.cost_range",
        "ABCHeight.Shift.floor_lower",
        "ABCHeight.Shift.from_bezout",
        "ABCHeight.Shift.from_bezout_exact",
        "ABCHeight.Units.certify",
        "ABCHeight.Units.deg_residual_cheaper",
        "ABCHeight.Units.extract",
        "ABCHeight.Units.jet_substitute",
        "ABCHeight.Units.jets",
        "ABCHeight.WideCap.affine_comparison",
        "ABCHeight.WideCap.bestPower_spec",
        "ABCHeight.WideCap.compare_search",
        "ABCHeight.WideCap.comparison",
        "ABCHeight.WideCap.global_comparison",
        "ABCHeight.WideCap.greatest",
        "ABCHeight.WideCap.index_ok",
        "ABCHeight.WideCap.limit_le_search",
        "ABCHeight.WideCap.localize",
        "ABCHeight.WideCap.mem_maximizers",
        "ABCHeight.WideCap.positive",
        "ABCHeight.WideCap.ratio_strict",
        "ABCHeight.WideCap.search_ok",
        "ABCHeight.WideCap.sharp_comparison",
        "ABCHeight.WideCap.sharp_floor",
        "ABCHeight.WideCap.sharp_search",
        "ABCHeight.WideCap.shifted",
        "ABCHeight.WideCap.signed",
        "ABCHeight.WideCap.signed_above",
        "ABCHeight.WideCap.signed_power",
        "ABCHeight.WideCap.signed_search",
        "ABCHeight.WideCap.signed_strict",
        "ABCHeight.WideCap.signed_tenths",
        "ABCHeight.WideCap.signed_uniform",
        "OAI.NumberTheory.ABC.DigitTransport.Cost.TiltRate.budget",
        "OAI.NumberTheory.ABC.DigitTransport.Fold.expand",
        "OAI.NumberTheory.ABC.Transport.Delayed.delayed_schedule",
        "OAI.NumberTheory.ABC.Transport.Delayed.prepend",
    },
    "ABCJet": {
        "ABCHeight.Direct.positive",
        "ABCHeight.Direct.signed",
        "ABCHeight.Direct.signed_power",
        "ABCHeight.Direct.signed_uniform",
        "ABCHeight.Direct.power_bound",
        "ABCHeight.Direct.finite_moving",
        "ABCHeight.Direct.benchmark_kernel",
        "ABCHeight.Asym.divisor_38",
        "ABCHeight.Digits.logarithmic_cost",
        "ABCHeight.Shift.delayed_master",
        "ABCHeight.Shift.delayed_below",
        "ABCHeight.Shift.eighth_35",
        "ABCHeight.Shift.sixteenth_60",
        "ABCHeight.Shift.quartic_474",
        "ABCHeight.Joint.delayed",
        "ABCHeight.Joint.delayed_11",
        "ABCHeight.Joint.delayed_16",
        "ABCHeight.Joint.delayed_64",
        "ABCHeight.Joint.delayed_128",
        "ABCHeight.Joint.quartic_455",
        "ABCHeight.Joint.delayed_gt_39",
        "ABCHeight.Joint.delayed_gt_57",
        "ABCHeight.Joint.delayed_gt_227",
        "ABCHeight.Joint.delayed_gt_454",
        "ABCHeight.Joint.every_defect",
        "ABCHeight.Joint.mem_maximizers",
        "ABCHeight.Joint.bestPower_spec",
        "ABCHeight.Digits.tuned_range",
        "ABCHeight.Shift.tuned_master",
        "ABCHeight.Shift.tuned_below",
        "ABCHeight.Shift.from_tuned",
        "ABCHeight.Joint.every_jet_defect",
        "ABCHeight.Joint.every_jet_index",
        "ABCHeight.Joint.jet_limits",
        "ABCHeight.Joint.jet_budget",
        "ABCHeight.Joint.improved_tuned",
        "ABCHeight.Joint.jet_11",
        "ABCHeight.Joint.jet_128",
        "ABCHeight.Joint.jet_16",
        "ABCHeight.Joint.jet_64",
        "ABCHeight.Joint.jet_main",
        "ABCHeight.Joint.jet_tower",
        "ABCHeight.Joint.quartic_402",
        "ABCHeight.Joint.quartic_402_odd",
        "ABCHeight.Joint.jet_gt_37",
        "ABCHeight.Joint.jet_gt_52",
        "ABCHeight.Joint.jet_gt_202",
        "ABCHeight.Joint.jet_gt_401",
        "ABCHeight.Jet.bits_spec",
        "ABCHeight.Jet.index_ok",
        "ABCHeight.Jet.shifted",
        "ABCHeight.Jet.positive",
        "ABCHeight.Jet.signed",
        "ABCHeight.Jet.signed_power",
        "ABCHeight.Jet.signed_uniform",
        "ABCHeight.Jet.signed_strict",
        "ABCHeight.Jet.signed_tenths",
        "ABCHeight.Jet.score_le",
        "ABCHeight.Jet.affine_comparison",
        "ABCHeight.Jet.global_comparison",
        "ABCHeight.Jet.sharp_floor",
        "ABCHeight.Jet.sharp_comparison",
        "ABCHeight.Jet.ratio_strict",
        "ABCHeight.Jet.localize",
        "ABCHeight.Jet.greatest",
        "ABCHeight.Jet.comparison",
        "ABCHeight.Jet.search_ok",
        "ABCHeight.Jet.compare_search",
        "ABCHeight.Jet.sharp_search",
        "ABCHeight.Jet.mem_maximizers",
        "ABCHeight.Jet.bestPower_spec",
        "ABCHeight.Jet.signed_above",
        "ABCHeight.Jet.signed_search",
    },
    "ABCCap": {
        "ABCHeight.Mixed.Row.large_potentials",
        "ABCHeight.Mixed.linear_large",
        "ABCHeight.Mixed.shared_input",
        "ABCHeight.Mixed.shared_polar",
        "ABCHeight.Digits.mixed_range",
        "ABCHeight.Certified.improved_mixed",
        "ABCHeight.Certified.every_mixed_defect",
        "ABCHeight.Certified.mixed_11",
        "ABCHeight.Certified.mixed_16",
        "ABCHeight.Certified.mixed_64",
        "ABCHeight.Certified.mixed_128",
        "ABCHeight.Certified.quartic_221_odd",
        "ABCHeight.Certified.quartic_221",
        "ABCHeight.Cap.index_ok",
        "ABCHeight.Cap.shifted",
        "ABCHeight.Cap.signed_uniform",
        "ABCHeight.Cap.signed_strict",
        "ABCHeight.Cap.signed_power",
        "ABCHeight.Cap.signed_tenths",
        "ABCHeight.Cap.positive",
        "ABCHeight.Cap.signed",
        "ABCHeight.Cap.affine_comparison",
        "ABCHeight.Cap.global_comparison",
        "ABCHeight.Cap.sharp_floor",
        "ABCHeight.Cap.sharp_comparison",
        "ABCHeight.Cap.ratio_strict",
        "ABCHeight.Cap.localize",
        "ABCHeight.Cap.greatest",
        "ABCHeight.Cap.comparison",
        "ABCHeight.Cap.search_ok",
        "ABCHeight.Cap.compare_search",
        "ABCHeight.Cap.sharp_search",
        "ABCHeight.Cap.mem_maximizers",
        "ABCHeight.Cap.bestPower_spec",
        "ABCHeight.Cap.signed_above",
        "ABCHeight.Cap.signed_search",
    },
    "ABCBezout": {
        "ABCHeight.Certified.improved_bezout",
        "ABCHeight.Digits.bezout_range",
        "ABCHeight.Digits.feasible_iff",
        "ABCHeight.Digits.logarithmic_cost",
        "ABCHeight.Joint.improved_bezout",
        "ABCHeight.Shift.Setup.bezout_labels",
        "ABCHeight.Shift.from_bezout",
        "ABCHeight.Units.certify",
        "ABCHeight.Units.deg_residual_cheaper",
        "ABCHeight.Units.extract",
        "ABCHeight.Units.jet_substitute",
        "ABCHeight.Units.jets",
        "OAI.NumberTheory.ABC.DigitTransport.Cost.TiltRate.budget",
        "OAI.NumberTheory.ABC.DigitTransport.Fold.expand",
        "OAI.NumberTheory.ABC.Transport.Delayed.delayed_schedule",
        "ABCHeight.Mixed.Row.large_potentials",
        "ABCHeight.Mixed.linear_large",
        "ABCHeight.Mixed.shared_input",
        "ABCHeight.Mixed.shared_polar",
        "ABCHeight.Shift.bezout_master",
        "ABCHeight.Shift.bezout_below",
        "ABCHeight.Joint.every_bezout_defect",
        "ABCHeight.Joint.bezout_10",
        "ABCHeight.Joint.bezout_gt_16",
        "ABCHeight.Joint.bezout_cost_17",
        "ABCHeight.Joint.bezout_11",
        "ABCHeight.Joint.bezout_gt_18",
        "ABCHeight.Joint.bezout_cost_19",
        "ABCHeight.Joint.bezout_16",
        "ABCHeight.Joint.bezout_gt_25",
        "ABCHeight.Joint.bezout_cost_26",
        "ABCHeight.Joint.bezout_64",
        "ABCHeight.Joint.bezout_gt_93",
        "ABCHeight.Joint.bezout_cost_94",
        "ABCHeight.Joint.bezout_101",
        "ABCHeight.Joint.bezout_gt_145",
        "ABCHeight.Joint.bezout_cost_146",
        "ABCHeight.Joint.bezout_128",
        "ABCHeight.Joint.bezout_gt_183",
        "ABCHeight.Joint.bezout_cost_184",
        "ABCHeight.Joint.quartic_184_odd",
        "ABCHeight.Joint.quartic_184",
        "ABCHeight.Patch.index_ok",
        "ABCHeight.Patch.shifted",
        "ABCHeight.Patch.signed_uniform",
        "ABCHeight.Patch.signed_strict",
        "ABCHeight.Patch.signed_power",
        "ABCHeight.Patch.signed_tenths",
        "ABCHeight.Patch.positive",
        "ABCHeight.Patch.signed",
        "ABCHeight.Patch.affine_comparison",
        "ABCHeight.Patch.global_comparison",
        "ABCHeight.Patch.sharp_floor",
        "ABCHeight.Patch.sharp_comparison",
        "ABCHeight.Patch.ratio_strict",
        "ABCHeight.Patch.localize",
        "ABCHeight.Patch.greatest",
        "ABCHeight.Patch.comparison",
        "ABCHeight.Patch.search_ok",
        "ABCHeight.Patch.compare_search",
        "ABCHeight.Patch.sharp_search",
        "ABCHeight.Patch.mem_maximizers",
        "ABCHeight.Patch.bestPower_spec",
        "ABCHeight.Patch.signed_above",
        "ABCHeight.Patch.signed_search",
    },
    "ABCWideCap": {
        "ABCHeight.Certified.improved_bezout",
        "ABCHeight.Digits.bezout_range",
        "ABCHeight.Digits.feasible_iff",
        "ABCHeight.Digits.logarithmic_cost",
        "ABCHeight.Joint.improved_bezout",
        "ABCHeight.Shift.Setup.bezout_labels",
        "ABCHeight.Shift.from_bezout",
        "ABCHeight.Units.certify",
        "ABCHeight.Units.deg_residual_cheaper",
        "ABCHeight.Units.extract",
        "ABCHeight.Units.jet_substitute",
        "ABCHeight.Units.jets",
        "OAI.NumberTheory.ABC.DigitTransport.Cost.TiltRate.budget",
        "OAI.NumberTheory.ABC.DigitTransport.Fold.expand",
        "OAI.NumberTheory.ABC.Transport.Delayed.delayed_schedule",
        "ABCHeight.Mixed.Row.large_potentials",
        "ABCHeight.Mixed.linear_large",
        "ABCHeight.Mixed.shared_input",
        "ABCHeight.Mixed.shared_polar",
        "ABCHeight.Shift.bezout_master",
        "ABCHeight.Shift.bezout_below",
        "ABCHeight.Mixed.scalar_cost",
        "ABCHeight.Joint.every_expanded_defect",
        "ABCHeight.Joint.expanded_8",
        "ABCHeight.Joint.expanded_gt_15",
        "ABCHeight.Joint.expanded_cost_16",
        "ABCHeight.Joint.expanded_10",
        "ABCHeight.Joint.expanded_gt_16",
        "ABCHeight.Joint.expanded_cost_17",
        "ABCHeight.Joint.expanded_11",
        "ABCHeight.Joint.expanded_gt_17",
        "ABCHeight.Joint.expanded_cost_18",
        "ABCHeight.Joint.expanded_16",
        "ABCHeight.Joint.expanded_gt_24",
        "ABCHeight.Joint.expanded_cost_25",
        "ABCHeight.Joint.expanded_64",
        "ABCHeight.Joint.expanded_gt_92",
        "ABCHeight.Joint.expanded_cost_93",
        "ABCHeight.Joint.expanded_101",
        "ABCHeight.Joint.expanded_gt_144",
        "ABCHeight.Joint.expanded_cost_145",
        "ABCHeight.Joint.expanded_128",
        "ABCHeight.Joint.expanded_gt_182",
        "ABCHeight.Joint.expanded_cost_183",
        "ABCHeight.Joint.quartic_183_odd",
        "ABCHeight.Joint.quartic_183",
        "ABCHeight.WideCap.index_ok",
        "ABCHeight.WideCap.shifted",
        "ABCHeight.WideCap.signed_uniform",
        "ABCHeight.WideCap.signed_strict",
        "ABCHeight.WideCap.signed_power",
        "ABCHeight.WideCap.signed_tenths",
        "ABCHeight.WideCap.positive",
        "ABCHeight.WideCap.signed",
        "ABCHeight.WideCap.affine_comparison",
        "ABCHeight.WideCap.global_comparison",
        "ABCHeight.WideCap.sharp_floor",
        "ABCHeight.WideCap.sharp_comparison",
        "ABCHeight.WideCap.ratio_strict",
        "ABCHeight.WideCap.localize",
        "ABCHeight.WideCap.greatest",
        "ABCHeight.WideCap.comparison",
        "ABCHeight.WideCap.search_ok",
        "ABCHeight.WideCap.compare_search",
        "ABCHeight.WideCap.sharp_search",
        "ABCHeight.WideCap.mem_maximizers",
        "ABCHeight.WideCap.bestPower_spec",
        "ABCHeight.WideCap.signed_above",
        "ABCHeight.WideCap.signed_search",
    },
}

CHOICE_MANIFEST = "1433035f3619fbd77fba0c788937f1a6624ef8b188d19ee039514007feda7ad8"
CHOICE_EXTRA = {
    "ABCHeight.Tilt.Collect.separate_norm",
    "ABCHeight.Tilt.Collect.separate_integral",
    "ABCHeight.Tilt.Collect.clear_tensor",
    "ABCHeight.Tilt.Collect.separate",
    "ABCHeight.Tilt.Collect.entropy_le_log₂",
    "ABCHeight.Tilt.Collect.entropy_cost",
    "ABCHeight.Tilt.Collect.choice_entropy",
    "ABCHeight.Tilt.Collect.entropy_strict",
    "ABCHeight.Tilt.Collect.local_bound",
    "ABCHeight.Tilt.Collect.finite_light",
    "ABCHeight.Tilt.Collect.finite_choice",
}
WIDTH_MANIFEST = "3ed0fa8111690c489b963f88f5fdf073f29fa04b9c8267f1dd5e994bb5122a3d"
WIDTH = {
    "ABCHeight.Tilt.cut_price",
    "ABCHeight.Tilt.low_bound",
    "ABCHeight.Tilt.logarithmic_price",
    "ABCHeight.Tilt.logarithm_order",
    "ABCHeight.Tilt.Sphere.identical",
    "ABCHeight.Tilt.Sphere.corner_lower",
    "ABCHeight.Tilt.Sphere.sharp_width",
    "ABCHeight.Tilt.Collect.cut_price_collect",
    "ABCHeight.Tilt.Collect.variational",
    "ABCHeight.Tilt.Collect.entropy_bound",
    "ABCHeight.Tilt.Collect.menu64",
    "ABCHeight.Tilt.Collect.collected_price",
    "ABCHeight.Tilt.Collect.collected_width",
    "ABCHeight.Tilt.Collect.geometric_transfer",
}
ADVANCES_MANIFEST = "c634e3376c01d1baaf6811c377696929f7f1f7a72170d6aa10372bd47b3b6469"
ADVANCES = {
    "ABCHeight.Tilt.logarithmic",
    "ABCHeight.Tilt.logarithmic_price",
    "ABCHeight.Tilt.logarithm_order",
    "ABCHeight.Tilt.logarithm_needed",
    "ABCHeight.Tilt.cut_price",
    "ABCHeight.Tilt.low_bound",
    "ABCHeight.Tilt.Sphere.shell",
    "ABCHeight.Tilt.Sphere.identical",
    "ABCHeight.Tilt.Sphere.corner_lower",
    "ABCHeight.Tilt.Sphere.on_sites_lower",
    "ABCHeight.Tilt.Sphere.sharp_width",
    "ABCHeight.Direct.adjusted_finite",
    "ABCHeight.Direct.adjusted_attained",
    "ABCHeight.Direct.adjusted_gt",
    "ABCHeight.Direct.adjusted_irrational",
    "ABCHeight.Direct.adjusted_transcendental",
    "ABCHeight.Direct.adjusted_unique",
    "ABCHeight.Direct.least_adjusted",
    "ABCHeight.Cauchy.Residual.carry_kernel_exact",
    "ABCHeight.Cauchy.Residual.comm_rank",
    "ABCHeight.Cauchy.Residual.comm_kernel",
    "OAI.NumberTheory.ABC.Count.Maximum.maximum",
    "OAI.NumberTheory.ABC.Count.Maximum.calls2",
    "ABCHeight.Shift.from_supply",
    "OAI.NumberTheory.ABC.Count.Reverse.lower",
    "ABCHeight.Joint.joint_supply",
    "ABCHeight.Joint.improved",
    "ABCHeight.Joint.main",
    "ABCHeight.Joint.sixteenth_64",
    "ABCHeight.Joint.quartic_of_odd",
    "ABCHeight.Joint.quartic_511",
    "ABCHeight.Joint.quartic_511_odd",
    "ABCHeight.Joint.every_index",
    "ABCHeight.Joint.every_defect",
    "ABCHeight.Joint.global_comparison",
    "ABCHeight.Joint.comparison",
    "ABCHeight.Joint.leading",
    "ABCHeight.Joint.ratio_strict",
    "ABCHeight.Joint.localize",
    "ABCHeight.Joint.greatest",
    "ABCHeight.Joint.least",
    "ABCHeight.Joint.index_eq",
    "ABCHeight.Joint.searchLimit_eq",
    "ABCHeight.Joint.mem_maximizers",
    "ABCHeight.Joint.bestPower_spec",
    "ABCHeight.Separate.violation_shift",
    "ABCHeight.Quad.partition_bound",
    "ABCHeight.Quad.credit_mean",
    "ABCHeight.Quad.count_input",
    "ABCHeight.Quad.cert_input",
    "ABCHeight.Quad.second_grouping",
    "ABCHeight.Quad.cube_charge",
    "ABCHeight.Quad.cubeful_charge",
    "ABCHeight.Quad.weak_gain",
    "ABCHeight.Quad.certificate",
    "ABCHeight.Quad.any_side",
    "ABCHeight.Quad.gap",
    "ABCHeight.Quad.benchmark_joint",
    "ABCHeight.Quad.benchmark_joint_powers",
    "ABCHeight.Quad.benchmark_joint_powerful",
    "ABCHeight.Quad.benchmark_square",
    "ABCHeight.Quad.benchmark_powerful",
    "ABCHeight.Quad.benchmark_joint_explicit",
    "ABCHeight.Quad.benchmark_square_explicit",
    "ABCHeight.Quad.benchmark_powerful_explicit",
}
SWITCHES_MANIFEST = "bc3fb4788f53ea754ec604d543c0ca3e151b1a0514ce43b23583e646607de8e0"
SWITCHES = {
    "Setup.gelfondSchneider",
    "ABCHeight.Direct.quality_transcendental",
    "ABCHeight.Direct.algebraic_pair",
    "ABCHeight.Direct.same_quality",
    "ABCHeight.Direct.quality_finite",
    "ABCHeight.Direct.quality_attained",
    "ABCHeight.Direct.quality_one_score",
    "ABCHeight.Direct.record_transcendental",
    "ABCHeight.Direct.unique_quality_record",
    "ABCHeight.Direct.switch_value",
    "ABCHeight.Direct.three_logs_independent",
    "ABCHeight.Direct.no_three",
    "ABCHeight.Direct.exactly_two",
    "ABCHeight.Direct.transcendental_tie",
    "ABCHeight.Direct.large_quotient",
    "ABCHeight.Direct.beats_height",
    "ABCHeight.Direct.locally_finite_switches",
    "ABCHeight.Direct.next_switch",
    "ABCHeight.Direct.switches_near_one",
    "ABCHeight.Direct.infinitely_many_switches",
    "ABCHeight.Direct.switch_transcendental",
}
OPTIMAL_MANIFEST = "c5c95edb6fffffffadf311212f505bd86c7ea2968f20605442588f633f342591"
OPTIMAL = {
    "ABCHeight.Direct.same_tower",
    "ABCHeight.Direct.least",
    "ABCHeight.Direct.rational_index",
    "ABCHeight.Direct.all_indices",
    "ABCHeight.Direct.beyond_floor",
    "ABCHeight.Direct.sharp_indices",
    "ABCHeight.Direct.improved_log",
    "ABCHeight.Direct.witness_dominates",
    "ABCHeight.Direct.spare",
    "ABCHeight.Direct.strict_tail",
    "ABCHeight.Direct.global_iff_local",
    "ABCHeight.Direct.best_exists",
    "ABCHeight.Direct.reduced_iff",
    "ABCHeight.Direct.reduced_nonempty",
    "ABCHeight.Direct.least_multiplier",
    "ABCHeight.Direct.unique_support",
    "ABCHeight.Direct.same_record",
    "ABCHeight.Direct.one_list",
    "ABCHeight.Direct.best_between",
    "ABCHeight.Direct.record_order",
    "ABCHeight.Direct.recover_log",
    "ABCHeight.Direct.recover_spec",
    "ABCHeight.Direct.all_ties",
    "ABCHeight.Direct.identical_codes",
    "ABCHeight.Direct.smallPower_exact",
    "ABCHeight.Direct.small_computable",
}
DIRECT = {
    "ABCHeight.Direct.positive", "ABCHeight.Direct.signed",
    "ABCHeight.Direct.signed_power", "ABCHeight.Direct.signed_uniform",
    "ABCHeight.Direct.power_bound", "ABCHeight.Direct.finite_moving",
    "ABCHeight.Direct.benchmark_kernel", "ABCHeight.Asym.divisor_38",
}
REQUIRED = {
    "OAI.NumberTheory.ABC.abc.variants.lt_constant_mul",
    "OAI.NumberTheory.ABC.Effective.log_radical_bound",
    "PrimeFactorABC.positive",
    "PrimeFactorABC.signed",
    "PrimeFactorABC.finite_benchmark",
    "TwoNorms.Benchmark.index_bound",
    "TwoNorms.Benchmark.effective_finite",
    "CheckedABC.pointwise",
    "CheckedABC.quartic",
    "CheckedABC.weighted_region",
    "CheckedABC.large_kernel",
    "CheckedABC.benchmark_row",
    "CheckedABC.finite_progression",
    "CheckedABC.exact_benchmark_search",
    "CheckedABC.exact_quartic_search",
    "WeightedABC.example_exception",
}
REFINED = {
    "ABCHeight.feasible_iff",
    "ABCHeight.benchmark_sharp",
    "ABCHeight.benchmark_minimal",
    "ABCHeight.benchmark_bound",
    "ABCHeight.sharp_scale",
    "ABCHeight.inverted",
    "ABCHeight.Digits.feasible_iff",
    "ABCHeight.Digits.floor_minimum",
    "ABCHeight.Digits.floor_cost",
    "ABCHeight.Envelope.lower",
    "ABCHeight.Envelope.sharp",
    "ABCHeight.Envelope.coefficient_bounds",
    "ABCHeight.Envelope.standard_floor",
    "OAI.NumberTheory.ABC.DigitTransport.target_floor",
    "OAI.NumberTheory.ABC.Count.Sharp.calls",
    "ABCHeight.Sharp.signedLine",
    "ABCHeight.Sharp.weighted_radical",
    "ABCHeight.Sharp.general_unconditional",
    "ABCHeight.Sharp.smooth_sixteenth_unconditional",
    "ABCHeight.Powers.mass_of_powers",
    "ABCHeight.Powers.two_powers",
    "ABCHeight.Refined.main",
    "ABCHeight.Refined.smooth",
    "ABCHeight.Refined.weighted",
    "ABCHeight.Refined.mordell_40",
    "ABCHeight.Refined.mordell_57",
    "ABCHeight.Refined.benchmark",
    "ABCHeight.Refined.divisor_40",
    "ABCHeight.Refined.divisor_57",
    "ABCHeight.Refined.kernel_40",
    "ABCHeight.Refined.kernel_57",
    "ABCHeight.Refined.kernel_threshold",
    "ABCHeight.Refined.quartic_594",
    "ABCHeight.Refined.quartic_region",
    "ABCHeight.Refined.quartic_exact",
    "ABCHeight.Refined.benchmark_exact",
    "ABCHeight.Refined.integer_defect",
    "ABCHeight.Refined.smooth_defect",
    "ABCHeight.Refined.quartic_defect",
}
COMPACT = {
    "OAI.NumberTheory.ABC.DigitTransport.target_floor",
    "ABCHeight.Digits.feasible_iff",
    "ABCHeight.Digits.cost_lower",
    "ABCHeight.Digits.cost_upper",
    "ABCHeight.Barriers.fixed_height",
    "ABCHeight.Barriers.variable_height",
    "ABCHeight.Barriers.channel_bound",
    "ABCHeight.Barriers.polynomial_cap",
    "ABCHeight.PriceFloor.Prices.packet_floor",
    "ABCHeight.PriceFloor.Prices.logarithmic_floor",
    "ABCHeight.Shift.affine_unconditional",
    "ABCHeight.Shift.general_unconditional",
    "ABCHeight.Shift.main",
    "ABCHeight.Shift.feasible_iff",
    "ABCHeight.Shift.optimized",
    "ABCHeight.Shift.eighth_optimal",
    "ABCHeight.Shift.sixteenth_optimal",
    "ABCHeight.Shift.sixtyfourth_optimal",
    "ABCHeight.Shift.quartic_optimal",
    "ABCHeight.Shift.eighth_38",
    "ABCHeight.Shift.sixteenth_66",
    "ABCHeight.Shift.quartic_all_532",
    "ABCHeight.Shift.quartic_decomposition",
    "ABCHeight.Shift.power_kernel",
    "ABCHeight.Shift.square_divisor",
    "ABCHeight.Shift.univariate_266",
    "ABCHeight.Shift.integer_defect",
    "ABCHeight.Shift.quartic_defect",
    "ABCHeight.Shift.full_region",
    "ABCHeight.Shift.no_equality",
    "ABCHeight.Shift.full_exact",
    "ABCHeight.Shift.quartic_exact",
    "ABCHeight.Shift.benchmark_exact",
    "ABCHeight.Asym.count_input",
    "ABCHeight.Asym.line_input",
    "ABCHeight.Asym.cert_input",
    "ABCHeight.Asym.certificate",
    "ABCHeight.Asym.sum_bound",
    "ABCHeight.Asym.successor_bound",
    "ABCHeight.Asym.defect",
    "ABCHeight.Asym.smooth_at",
    "ABCHeight.Asym.smooth_defect",
    "ABCHeight.Asym.square_tower",
    "ABCHeight.Asym.benchmark",
    "ABCHeight.Asym.divisor_38",
    "ABCHeight.Asym.kernel_38",
    "ABCHeight.Asym.kernel_threshold",
}
COMPARISON = {
    "ABCHeight.Tangent.lower",
    "ABCHeight.CutArc.centre_max",
    "ABCHeight.CutArc.tag_no_gain",
    "ABCHeight.CutArc.strict_crossing",
    "ABCHeight.CutPrice.incidence",
    "ABCHeight.CutPrice.Law.linear_price",
    "ABCHeight.CutPrice.RankRule.classification",
    "ABCHeight.CutPrice.Law.single_cut",
    "ABCHeight.CutDual.Family.finite_cover",
    "ABCHeight.CutDual.Family.dual_iff",
    "ABCHeight.Cyclic.all_ranks",
    "ABCHeight.Cyclic.factor_rank",
    "ABCHeight.Cyclic.sharp_scalars",
    "ABCHeight.Decoder.small_marked",
    "ABCHeight.Decoder.eliminate",
    "ABCHeight.Decoder.marked_gain",
    "ABCHeight.Decoder.threshold",
    "ABCHeight.Cyclic.legal_height",
    "ABCHeight.Cyclic.size_exp",
    "ABCHeight.Cyclic.scalar_size",
    "ABCHeight.Cyclic.scalar_error",
    "ABCHeight.Cyclic.excess",
    "ABCHeight.Cuts.fork_band",
    "ABCHeight.Cuts.distinguish_cuts",
    "ABCHeight.Cuts.no_profile_menu",
    "ABCHeight.Cuts.spread_eventually",
    "ABCHeight.Cuts.not_rank_only",
    "ABCHeight.Cuts.no_plane_menu",
    "ABCHeight.Cuts.no_planar_rank_menu",
    "ABCHeight.Cuts.profile_both",
    "ABCHeight.Cuts.profile_ghz",
    "ABCHeight.Cuts.no_three_wire_menu",
    "ABCHeight.Grouped.alternatives",
    "ABCHeight.Grouped.hit_budget",
    "ABCHeight.Grouped.benchmark_scale",
    "ABCHeight.PolarMargin.affine",
    "ABCHeight.PolarMargin.critical",
    "ABCHeight.PolarMargin.boundary",
    "ABCHeight.PolarMargin.nine_percent",
    "ABCHeight.Ratio.Overlap.arch",
    "ABCHeight.Ratio.Menu.overlap_balance",
    "ABCHeight.Ratio.Menu.strict_entropy",
    "ABCHeight.Ratio.Overlap.tangent_exp",
    "ABCHeight.Ratio.Overlap.balance",
    "ProbeVolume.two_sided_replacement",
    "ABCHeight.Stability.single_iff_euclidean",
    "ABCHeight.Minors.rank_loss",
    "ABCHeight.Minors.minor_dvd",
    "ABCHeight.Cuts.no_menu",
    "ABCHeight.Stability.sharp",
    "ABCHeight.Stability.arch_iff_single",
    "ABCHeight.Minors.four_sites",
    "ABCHeight.Stability.arch_iff_uniform",
    "ProbeVolume.combined",
    "ProbeVolume.one_target",
    "ProbeVolume.budget",
    "ProbeVolume.rank_budget",
    "ABCHeight.Displacement.taylor_bound",
    "ABCHeight.Displacement.rank_displacement",
    "ABCHeight.Displacement.projected_displacement",
    "ABCHeight.Displacement.translation_bound",
    "ABCHeight.Displacement.degree_floor",
    "ABCHeight.Displacement.fixed_block",
    "ABCHeight.Displacement.triangular_choice",
    "ABCHeight.Displacement.transport_choice",
    "ABCHeight.Displacement.transport_bound",
    "ABCHeight.Ratio.arch_log",
    "ABCHeight.Ratio.cost_entropy",
    "ABCHeight.Ratio.Menu.rank_bound",
    "ABCHeight.Ratio.Menu.entropy_balance",
    "ABCHeight.Ratio.finite_log",
    "ABCHeight.Ratio.Data.balance",
    "ABCHeight.Ratio.gram_log",
    "ABCHeight.Ratio.rank_eventually",
    "ABCHeight.Ratio.limiting_le",
    "ABCHeight.Ratio.choose_rotation",
    "ABCHeight.Ratio.energy_scale",
    "ProbeVolume.two_sided",
    "ABCHeight.CutDual.finite_actual",
    "ABCHeight.CutDual.midpoint_cap",
    "ABCHeight.CutDual.long_mask",
    "ABCHeight.CutDual.mixed_cover",
}
IMPORT = re.compile(
    r"^[ \t]*(?:(?:public|private|meta|all)[ \t]+)*import[ \t]+(?:all[ \t]+)?([\w.]+)",
    re.MULTILINE,
)
AXIOMS = re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]")


def command(*args: str | Path, cwd: Path, env=None) -> str:
    proc = subprocess.run(
        args, cwd=cwd, env=env, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT, text=True, check=False,
    )
    if proc.returncode:
        raise RuntimeError(f"{args[0]} exited with {proc.returncode}\n{proc.stdout}")
    return proc.stdout


def revision(root: Path, pin: str) -> None:
    actual = command("git", "rev-parse", "HEAD", cwd=root).strip()
    if actual != pin:
        raise RuntimeError(f"{root} is at {actual}, expected {pin}")


def math_paths(mathlib: Path, upstream: Path) -> list[Path]:
    revision(mathlib, MATHLIB)
    manifest = json.loads((upstream / "lake-manifest.json").read_text())
    pins = {p["name"]: p["rev"] for p in manifest["packages"]}
    if pins["mathlib"] != MATHLIB:
        raise RuntimeError("The upstream Mathlib pin changed")
    deps = json.loads((mathlib / "lake-manifest.json").read_text())["packages"]
    out = [mathlib / ".lake/build/lib/lean"]
    if not (out[0] / "Mathlib.olean").is_file():
        raise RuntimeError("Run lake exe cache get in the Mathlib checkout first")
    for package in deps:
        name = package["name"]
        if package["rev"] != pins[name]:
            raise RuntimeError(f"Inconsistent dependency {name}")
        root = mathlib / ".lake/packages" / name
        revision(root, pins[name])
        out.append(root / ".lake/build/lib/lean")
    return out


def relative(module: str) -> Path:
    return Path(*module.split(".")).with_suffix(".lean")


def sources(upstream: Path, build: Path, refined: bool = False, *,
            compact: bool = False, direct: bool = False,
            comparison: bool = False, optimal: bool = False,
            switches: bool = False, advances: bool = False,
            width: bool = False, choice: bool = False, jet: bool = False,
            mixed: bool = False, bezout: bool = False,
            widecap: bool = False, filiform: bool = False,
            records: bool = False, packing: bool = False, rigidity: bool = False) -> dict[str, set[str]]:
    """Copy the upstream implementation files and our own transitive imports."""
    graph: dict[str, set[str]] = {}
    files: dict[str, bytes] = {}

    generated: dict[str, bytes] = {}
    # Resolve each supplemental proof before falling back to --advances.
    active = [k for k, yes in (("jet", jet), ("mixed", mixed),
                               ("bezout", bezout), ("widecap", widecap),
                               ("filiform", filiform), ("packing", packing),
                               ("rigidity", rigidity), ("records", records)) if yes]
    if len(active) > 1:
        raise ValueError("Select exactly one supplemental proof")
    extra = {}
    if active:
        option = active[0]
        entry, total, unchanged, digest, layers = SUPPLEMENTS[option]
        data = (HERE / option / "sources.json").read_bytes()
        if hashlib.sha256(data).hexdigest() != digest:
            raise RuntimeError("Manifest mismatch")
        if packing:
            command(sys.executable, "-B", "generate.py", cwd=HERE / "packing")
            patch = upstream / "patches" / "PrimeNumberTheoremAnd-lean4341.patch"
            command(sys.executable, "-B", "extract_pnt.py", patch, build, cwd=HERE / "packing")
        for name, wanted in json.loads(data).items():
            if packing and name.startswith("PrimeNumberTheoremAnd."):
                extra[name] = (build / relative(name)).read_bytes()
                continue
            if name.startswith("OAI."):
                continue
            for folder in layers:
                file = HERE / folder / relative(name)
                if file.is_file():
                    body = file.read_bytes()
                    if hashlib.sha256(body).hexdigest() == wanted:
                        extra[name] = body
                        break
        advances = not (packing or rigidity)
    width = width or choice
    switches = switches or advances
    optimal = optimal or switches
    direct = direct or optimal
    compact = compact or direct or comparison
    if compact and refined:
        raise ValueError("The two digit schedules use different source graphs")
    layer = HERE / ("compact" if compact else "refinements")
    if refined or compact:
        # The generator checks both its input from openai/math and its output.
        from refinements.digit_sources import digit_sources
        generated = digit_sources(upstream, compact=compact)

    def add(module: str) -> None:
        if module in graph:
            return
        path = relative(module)
        if module in extra:
            data = extra[module]
        elif module in generated:
            data = generated[module]
        elif module.startswith("OAI."):
            data = (upstream / path).read_bytes()
        elif choice and (HERE / "choice" / path).is_file():
            data = (HERE / "choice" / path).read_bytes()
        elif width and (HERE / "width" / path).is_file():
            data = (HERE / "width" / path).read_bytes()
        elif (width or advances) and (HERE / "advances" / path).is_file():
            data = (HERE / "advances" / path).read_bytes()
        elif switches and (HERE / "switches" / path).is_file():
            data = (HERE / "switches" / path).read_bytes()
        elif optimal and (HERE / "optimal" / path).is_file():
            data = (HERE / "optimal" / path).read_bytes()
        elif comparison and (HERE / "comparison" / path).is_file():
            data = (HERE / "comparison" / path).read_bytes()
        elif (direct or comparison) and (HERE / "direct" / path).is_file():
            data = (HERE / "direct" / path).read_bytes()
        elif (HERE / path).is_file():
            data = (HERE / path).read_bytes()
        elif (refined or compact) and (layer / path).is_file():
            data = (layer / path).read_bytes()
        elif compact and module == "GeometricBox":
            data = (HERE / "refinements" / path).read_bytes()
        else:
            data = (HERE.parent / "lean" / path).read_bytes()
        files[module] = data
        imports = set(IMPORT.findall(data.decode()))
        graph[module] = {
            m for m in imports if m.split(".")[0] not in {"Lean", "Mathlib", "Init", "Std"}
        }
        for dep in sorted(graph[module]):
            add(dep)

    add(entry if active else "ABCWrittenChoice" if choice else "ABCSharpWidth" if width else "ABCAdvances" if advances else
        "ABCChanges" if switches else "ABCOptimal" if optimal else
        "ABCComparison" if comparison else
        "ABCStandalone" if direct else "ABCCompact" if compact else
        "ABCRefined" if refined else "ABCChecked")
    if active or width or direct:
        layer_name, count, digest_pin = (
            (option, total, digest) if active else
            ("choice", 271, CHOICE_MANIFEST) if choice else
            ("width", 267, WIDTH_MANIFEST) if width else
            ("advances", 719, ADVANCES_MANIFEST) if advances else
            ("switches", 654, SWITCHES_MANIFEST) if switches else
            ("optimal", 637, OPTIMAL_MANIFEST) if optimal else
            ("direct", 624, MANIFEST)
        )
        manifest = (HERE / layer_name / "sources.json").read_bytes()
        if hashlib.sha256(manifest).hexdigest() != digest_pin:
            raise RuntimeError("Manifest mismatch")
        if len(graph) != count or json.loads(manifest) != {
            m: hashlib.sha256(v).hexdigest() for m, v in files.items()
        }:
            raise RuntimeError("Incorrect import closure or source change")
        for excluded in ("OAI.NumberTheory.ABC.Main", "OAI.NumberTheory.ABC.Effective.Main",
                         "ABCChecked", "OAIHeightBridge", "OAIClassicalBridge"):
            if excluded in graph:
                raise RuntimeError("Unexpected dependency " + excluded)
    elif refined or compact:
        expected = set(generated) | {p.stem for p in layer.glob("*.lean")}
        if comparison:
            filenames = {p.name for p in (HERE / "comparison").glob("*.lean")}
            for path in (layer, HERE / "direct", HERE.parent / "lean", HERE):
                overlap = filenames & {p.name for p in path.glob("*.lean")}
                if overlap:
                    raise RuntimeError(f"Duplicate module names {sorted(overlap)}")
            expected |= {p.stem for group in ("comparison", "direct")
                         for p in (HERE / group).glob("*.lean")}
        missing = expected - graph.keys()
        if missing:
            raise RuntimeError(f"Unverified local modules {sorted(missing)}")
    oai = sorted(m for m in graph if m.startswith("OAI."))
    digest = hashlib.sha256(b"".join(files[m] for m in oai)).hexdigest()
    expected_count = (unchanged if active else 247 if width else 519 if optimal else
                      515 if direct else 585)
    if len(oai) != expected_count or (not (active or width or direct) and digest != OAI_DIGEST):
        raise RuntimeError(f"Unexpected upstream closure ({len(oai)} modules, {digest})")
    for module, data in files.items():
        dest = build / relative(module)
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
    if active or width or direct:
        print("Source manifest SHA256", digest_pin)
        print(f"Verified {count} module sources. Neither upstream Main is imported.")
        return graph
    local = sorted(set(files) - set(oai))
    local_hash = hashlib.sha256()
    for module in local:
        local_hash.update(module.encode() + b"\0" + files[module] + b"\0")
    print(f"Upstream modules {len(oai)}, SHA-256 {digest}")
    print(f"Local modules {len(local)}, SHA-256 {local_hash.hexdigest()}")
    print("Local imports " + " ".join(local))
    return graph


def build_all(graph: dict[str, set[str]], build: Path, workers: int, env: dict) -> None:
    def compile_one(module: str) -> str:
        src = relative(module)
        flags = ["-DautoImplicit=false"] if module.startswith(("OAI.", "DigitTransport.")) else []
        report = command(
            "lean", "-DwarningAsError=true", *flags, "-R", ".",
            "-o", src.with_suffix(".olean"), src, cwd=build, env=env,
        )
        for name, ax in AXIOMS.findall(report):
            extra = {s.strip() for s in ax.split(",") if s.strip()} - STANDARD
            if extra:
                raise RuntimeError(f"{name} uses nonstandard axioms {extra}")
        return report

    levels = dict.fromkeys(graph, 0)
    for m in reversed(list(TopologicalSorter(graph).static_order())):
        for dep in graph[m]:
            levels[dep] = max(levels[dep], levels[m] + 1)
    schedule = TopologicalSorter(graph)
    schedule.prepare()
    ready, active, finished = [], {}, {}
    with ThreadPoolExecutor(max_workers=workers) as pool:
        while schedule.is_active():
            ready.extend(schedule.get_ready())
            ready.sort(key=lambda m: (levels[m], m))
            while ready and len(active) < workers:
                module = ready.pop()
                active[pool.submit(compile_one, module)] = module
            done, _ = wait(active, return_when=FIRST_COMPLETED)
            for future in done:
                module = active.pop(future)
                finished[module] = future.result()
                schedule.done(module)
                if len(finished) % 50 == 0:
                    print(f"Compiled {len(finished)} of {len(graph)}", file=sys.stderr)
    endpoint = next((name for name in SUPPLEMENT_CHECKS if name in graph), None)
    if endpoint:
        report = finished[endpoint]
        needed = SUPPLEMENT_CHECKS[endpoint]
    elif "ABCWrittenChoice" in graph:
        report = finished["ABCWrittenChoice"]
        needed = WIDTH | CHOICE_EXTRA
    elif "ABCSharpWidth" in graph:
        report = finished["ABCSharpWidth"]
        needed = WIDTH
    elif "ABCStandalone" in graph:
        report = finished["ABCStandalone"]
        needed = DIRECT
        if "ABCOptimal" in graph:
            report += finished["ABCOptimal"]
            needed = needed | OPTIMAL
        if "ABCChanges" in graph:
            report += finished["ABCChanges"]
            needed = needed | SWITCHES
        if "ABCAdvances" in graph:
            report += finished["ABCAdvances"]
            needed = needed | ADVANCES
    else:
        report = finished["ABCChecked"]
        needed = REQUIRED
    if "ABCRefined" in graph:
        report += finished["ABCRefined"]
        needed = REQUIRED | REFINED
    if "ABCCompact" in graph:
        report += finished["ABCCompact"]
        needed = REQUIRED | COMPACT
    if "ABCComparison" in graph:
        report += finished["ABCChecked"]
        report += finished["ABCComparison"]
        needed |= DIRECT | COMPARISON
    missing = needed - {name for name, _ in AXIOMS.findall(report)}
    if missing:
        raise RuntimeError(f"Missing axiom checks {sorted(missing)}")
    print(f"Compiled {len(finished)} modules with -DwarningAsError=true")
    print(report.rstrip(), flush=True)


def replay(graph: dict[str, set[str]], build: Path, env: dict, fresh: bool) -> None:
    targets = sorted({m.split(".")[0] for m in graph})
    output = command("leanchecker", "--verbose", *targets, cwd=build, env=env)
    actual = set(re.findall(r"^replaying (\S+)$", output, re.MULTILINE))
    if actual != set(graph):
        raise RuntimeError(f"Replay mismatch {sorted(actual ^ set(graph))}")
    print(f"leanchecker replayed {len(actual)} modules against their imports", flush=True)
    if fresh:
        target = next(x for x in (*SUPPLEMENT_CHECKS, "ABCWrittenChoice", "ABCSharpWidth", "ABCAdvances", "ABCChanges", "ABCOptimal", "ABCComparison", "ABCStandalone", "ABCCompact", "ABCRefined", "ABCChecked") if x in graph)
        output = command("leanchecker", "--verbose", "--fresh", target, cwd=build, env=env)
        if f"replaying {target} with --fresh" not in output:
            raise RuntimeError(f"Missing full replay confirmation\n{output}")
        print(f"leanchecker --fresh replayed {target} and all imported declarations", flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--openai", type=Path, required=True, help="root of openai/math")
    parser.add_argument("--mathlib", type=Path, required=True, help="built mathlib4 checkout")
    parser.add_argument("--workers", type=int, default=3)
    variant = parser.add_mutually_exclusive_group()
    variant.add_argument("--refined", action="store_true", help="check the first quantitative refinements")
    variant.add_argument("--compact", action="store_true", help="check the compact and asymmetric bounds")
    variant.add_argument("--direct", action="store_true", help="derive integer abc from the shifted estimate")
    variant.add_argument("--optimal", action="store_true", help="check the smaller exact search")
    variant.add_argument("--records", action="store_true", help="check the prescribed multiplier and general ties")
    variant.add_argument("--packing", action="store_true", help="check the lower bounds from cross-polytope packing")
    variant.add_argument("--rigidity", action="store_true", help="check the stabilizer and exact orbit count")
    variant.add_argument("--jet", action="store_true", help="check the derivative estimate")
    variant.add_argument("--mixed", action="store_true", help="check the shared interpolation estimate")
    variant.add_argument("--bezout", action="store_true", help="check the multiplicative correction")
    variant.add_argument("--filiform", action="store_true", help="check the filiform mask construction")
    variant.add_argument("--widecap", action="store_true", help="check the enlarged interpolation budget")
    variant.add_argument("--choice", action="store_true", help="check the 271-module finite-list criterion")
    variant.add_argument("--width", action="store_true", help="check the 267-module sharp width proof")
    variant.add_argument("--advances", action="store_true", help="check the smaller thresholds and sharp width")
    variant.add_argument("--switches", action="store_true", help="check the quality and switch results")
    variant.add_argument("--comparison", action="store_true", help="check the price and rank comparisons")
    parser.add_argument("--fresh", action="store_true", help="also replay from an empty environment")
    args = parser.parse_args()
    if args.workers < 1:
        parser.error("--workers must be positive")
    external = args.openai.resolve()
    revision(external, OAI)
    upstream = external / "lean"
    toolchain = (HERE / "lean-toolchain").read_text().strip()
    if (upstream / "lean-toolchain").read_text().strip() != toolchain:
        raise RuntimeError("Lean toolchain mismatch")
    env = dict(os.environ, ELAN_TOOLCHAIN=toolchain, LEAN_NUM_THREADS="2")
    version = command("lean", "--version", cwd=HERE, env=env).strip()
    if LEAN not in version or "version 4.34.1," not in version:
        raise RuntimeError(f"Incorrect Lean build {version}")
    libraries = math_paths(args.mathlib.resolve(), upstream)
    print(version)
    print(f"openai/math {OAI}")
    print(f"mathlib4 {MATHLIB}")
    with tempfile.TemporaryDirectory(prefix="abc-verify-") as tmp:
        build = Path(tmp)
        env["LEAN_PATH"] = os.pathsep.join(map(str, [build, *libraries]))
        graph = sources(upstream, build, args.refined, compact=args.compact,
                        direct=args.direct, comparison=args.comparison, optimal=args.optimal,
                        switches=args.switches, advances=args.advances, width=args.width,
                        choice=args.choice, jet=args.jet, mixed=args.mixed,
                        bezout=args.bezout, widecap=args.widecap,
                        filiform=args.filiform, packing=args.packing,
                        rigidity=args.rigidity, records=args.records)
        sys.stdout.flush()
        build_all(graph, build, args.workers, env)
        env["LEAN_NUM_THREADS"] = str(min(3, args.workers))
        replay(graph, build, env, args.fresh)


if __name__ == "__main__":
    main()
