"""Regressions for Lean 4.32 headers and the I1 closure's repeated imports."""
import unittest

from check_formalization import lean_imports


class Imports(unittest.TestCase):
    def test_repeated_command_on_one_line(self):
        self.assertEqual(lean_imports("import LogicUnity.A import LogicUnity.B"),
                         ["LogicUnity.A", "LogicUnity.B"])

    def test_public_import(self):
        self.assertEqual(lean_imports("public import LogicUnity.A\nimport LogicUnity.B\n"),
                         ["LogicUnity.A", "LogicUnity.B"])

    def test_meta_import(self):
        self.assertEqual(lean_imports("meta import LogicUnity.A\n"), ["LogicUnity.A"])

    def test_public_meta_import(self):
        self.assertEqual(lean_imports("public meta import LogicUnity.A\n"), ["LogicUnity.A"])

    def test_import_all(self):
        self.assertEqual(lean_imports("import all LogicUnity.A\n"
                                      "public meta import all Mathlib.Logic.Relation\n"),
                         ["LogicUnity.A", "Mathlib.Logic.Relation"])

    def test_multiline_import(self):
        self.assertEqual(lean_imports("import\n  LogicUnity.A\n"
                                      "public\n meta\n import\n all\n LogicUnity.B\n"),
                         ["LogicUnity.A", "LogicUnity.B"])

    def test_module_and_prelude_directives(self):
        self.assertEqual(lean_imports("module\n\nprelude\npublic import LogicUnity.A\n"),
                         ["LogicUnity.A"])

    def test_utf8_bom(self):
        self.assertEqual(lean_imports("\ufeffimport LogicUnity.A\n"), ["LogicUnity.A"])

    def test_nested_comments_do_not_add_dependencies(self):
        self.assertEqual(lean_imports("/- import False.A /- import False.B -/ -/\n"
                                      "import LogicUnity.A -- import False.C\n"),
                         ["LogicUnity.A"])

    def test_multiline_comment_inside_import(self):
        self.assertEqual(lean_imports("public /- note\n /- nested -/\n-/ meta import\n"
                                      "/- another\n comment -/ all LogicUnity.A\n"),
                         ["LogicUnity.A"])

    def test_comment_is_a_token_separator(self):
        self.assertEqual(lean_imports("import/- note -/LogicUnity.A\n"), ["LogicUnity.A"])

    def test_strings_in_body_do_not_add_dependencies(self):
        self.assertEqual(lean_imports('import LogicUnity.A\ndef s := "import False.A"\n'),
                         ["LogicUnity.A"])

    def test_body_boundary(self):
        self.assertEqual(lean_imports("import LogicUnity.A\npublic section\n"
                                      "syntax (name := hypothetical) \"import\" ident : command\n"),
                         ["LogicUnity.A"])

    def test_imports_after_body_are_not_header_dependencies(self):
        self.assertEqual(lean_imports("def unrelated := 0\nimport LogicUnity.A\n"), [])

    def test_private_import_is_rejected(self):
        with self.assertRaises(RuntimeError):
            lean_imports("private import LogicUnity.A\n")

    def test_reversed_modifiers_are_rejected(self):
        with self.assertRaises(RuntimeError):
            lean_imports("meta public import LogicUnity.A\n")

    def test_unsupported_modifiers_are_rejected(self):
        with self.assertRaises(RuntimeError):
            lean_imports("unsafe import LogicUnity.A\n")

    def test_missing_module_is_rejected(self):
        for source in ("import", "import\n", "public meta import all\n"):
            with self.subTest(source=source), self.assertRaises(RuntimeError):
                lean_imports(source)

    def test_quoted_module_identifier_is_rejected(self):
        with self.assertRaises(RuntimeError):
            lean_imports("import LogicUnity.«Needs.Special.Routing»\n")

    def test_misplaced_prelude_is_rejected(self):
        with self.assertRaises(RuntimeError):
            lean_imports("import LogicUnity.A\nprelude\n")

    def test_bad_token_is_rejected(self):
        with self.assertRaises(RuntimeError):
            lean_imports("import LogicUnity.A; malformed")


if __name__ == "__main__":
    unittest.main()
